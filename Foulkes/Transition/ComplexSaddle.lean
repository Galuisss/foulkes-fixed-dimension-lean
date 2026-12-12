import Foulkes.Transition.EmptyCountSaddle
import Mathlib.Analysis.Calculus.ImplicitContDiff

namespace Foulkes.FixedScale.Transition

open Finset Filter Topology
open scoped BigOperators Classical ContDiff
noncomputable section

private def complexDensity (q : ℂ) : ℂ := Complex.exp q/(1-Complex.exp q)

private theorem complexDensity_analyticAt {q : ℂ} (hq : 1-Complex.exp q ≠ 0) :
    AnalyticAt ℂ complexDensity q :=
  analyticAt_cexp.div (analyticAt_const.sub analyticAt_cexp) hq

/-- Complex count tilt of the finite Gaussian-binomial numerator. -/
def complexAxisTilt (d n : ℕ) (v s : ℂ) : ℂ :=
  v*∑ i ∈ range d, complexDensity (v*((n:ℂ)+i-s+1))

/-- Complex continuation of the zero-color spatial gradient. -/
def complexAxisLoad (d n : ℕ) (v s : ℂ) : ℂ :=
  ∑ i ∈ range d, (((i:ℂ)+1)*complexDensity (v*((i:ℂ)+1)) -
    ((n:ℂ)+i-s+1)*complexDensity (v*((n:ℂ)+i-s+1)))

/-- Spatial argument of an individual complex Euler factor. -/
def complexColorLog {r d : ℕ} (w : Fin (r+2) → ℂ) (i : PositiveAlphabet r d) : ℂ :=
  ∑ k, (i.val.2.val k:ℂ)*w k

private def complexColorMean {r d : ℕ} (a : PositiveAlphabet r d → ℂ)
    (w : Fin (r+2) → ℂ) (ξ : ℂ) : ℂ :=
  ∑ i, a i*complexDensity (ξ+complexColorLog w i)

/-- Holomorphic extension of the reduced stationary system. Both the
interpolation parameter and selected row loads may vary complexly. -/
def complexEmptyCountResidual {r l : ℕ} (x : Configuration r)
    (chart : (Fin l → ℂ) → (Fin (r+2) → ℂ)) (selected : Fin l → Fin (r+2))
    (scale : Fin l → ℝ) (u : (ℂ × (Fin l → ℂ)) × (ℂ × (Fin l → ℂ))) :
    ℂ × (Fin l → ℂ) :=
  let θ := u.1.1
  let load := u.1.2
  let s := (x.scale:ℂ)*u.2.1
  let w := chart u.2.2
  let ξ := (1-θ)*complexAxisTilt x.a x.b (w 0) s + θ*complexAxisTilt x.b x.a (w 0) s
  (u.2.1-((1-θ)*complexColorMean (d:=x.a) (fun _ => 1) w ξ +
      θ*complexColorMean (d:=x.b) (fun _ => 1) w ξ)/x.scale,
   fun k =>
     let j := selected k
     ((if j=0 then (1-θ)*complexAxisLoad x.a x.b (w 0) s+θ*complexAxisLoad x.b x.a (w 0) s else 0) +
       (1-θ)*complexColorMean (d:=x.a) (fun i => i.val.2.val j) w ξ +
       θ*complexColorMean (d:=x.b) (fun i => i.val.2.val j) w ξ - load k) / scale k)

private theorem complexDensity_ofReal (x : ℝ) : complexDensity (x:ℂ) = (binaryDensity x:ℂ) := by
  simp [complexDensity,binaryDensity,Complex.ofReal_exp]

private theorem complexAxisTilt_ofReal (d n : ℕ) (v s : ℝ) :
    complexAxisTilt d n (v:ℂ) s = (axisCountDeriv v d n s:ℂ) := by
  simp only [complexAxisTilt,axisCountDeriv,Complex.ofReal_mul,Complex.ofReal_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  have he := complexDensity_ofReal (v*((n:ℝ)+i-s+1))
  push_cast at he
  exact he

private theorem complexAxisLoad_ofReal (d n : ℕ) (v s : ℝ) :
    complexAxisLoad d n (v:ℂ) s = (axisSpatialLoad d n v s:ℂ) := by
  simp only [complexAxisLoad,axisSpatialLoad,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  have h₀ := complexDensity_ofReal (v*((i:ℝ)+1))
  have h₁ := complexDensity_ofReal (v*((n:ℝ)+i-s+1))
  push_cast at h₀ h₁ ⊢
  rw [h₀,h₁]

private theorem complexColorMean_ofReal {r d : ℕ} (a : PositiveAlphabet r d → ℝ)
    (w : Fin (r+2) → ℝ) (ξ : ℝ) :
    complexColorMean (fun i => (a i:ℂ)) (fun j => (w j:ℂ)) (ξ:ℂ) =
    (∑ i : PositiveAlphabet r d, a i*binaryDensity (ξ+positiveSpatialLog i w):ℝ) := by
  rw [complexColorMean,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  simp_rw [complexColorLog,← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_sum,
    ← Complex.ofReal_add,complexDensity_ofReal,positiveSpatialLog_apply,← Complex.ofReal_mul]

/-- Real evaluations of the complex system recover the exact
normalized stationary equations. -/
theorem complexEmptyCountResidual_ofReal {r l : ℕ} (x : Configuration r)
    (chart : (Fin l → ℂ) → (Fin (r+2) → ℂ)) (realChart : (Fin l → ℝ) → (Fin (r+2) → ℝ))
    (selected : Fin l → Fin (r+2)) (scale load : Fin l → ℝ) (t : ℝ) (y : ℝ × (Fin l → ℝ))
    (hc : chart (fun i => (y.2 i:ℂ)) = fun k => (realChart y.2 k:ℂ)) :
    let a := emptyCountSaddleResidual x t realChart selected load scale y
    complexEmptyCountResidual x chart selected scale ((t,fun j => (load j:ℂ)),(y.1,fun j => (y.2 j:ℂ))) =
      ((a.1:ℂ),fun j => (a.2 j:ℂ)) := by
  dsimp only
  let w := realChart y.2
  let s := x.scale*y.1
  let ξ := interpolatedCountTilt x.a x.b (w 0) t s
  have hξ : (1-(t:ℂ))*complexAxisTilt x.a x.b (w 0) s +
      t*complexAxisTilt x.b x.a (w 0) s = (ξ:ℂ) := by
    simp only [ξ,interpolatedCountTilt,complexAxisTilt_ofReal,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_sub,Complex.ofReal_one]
  have hM (d : ℕ) : complexColorMean (d:=d) (fun _ => 1) (fun k => (w k:ℂ)) (ξ:ℂ) =
      (positiveCountMean d (fun k => Real.exp (w k)) ξ:ℂ) := by
    simpa only [Complex.ofReal_one,one_mul,binaryDensity,positiveCountMean,Real.exp_add,exp_positiveSpatialLog] using
      complexColorMean_ofReal (d:=d) (fun _ => (1:ℝ)) w ξ
  have hL (d : ℕ) (j : Fin (r+2)) :
      complexColorMean (d:=d) (fun i => i.val.2.val j) (fun k => (w k:ℂ)) (ξ:ℂ) =
      (positiveSpatialLoad d w ξ j:ℂ) := by
    simpa only [Complex.ofReal_natCast,positiveSpatialLoad] using
      complexColorMean_ofReal (d:=d) (fun i => (i.val.2.val j:ℝ)) w ξ
  simp only [complexEmptyCountResidual,emptyCountSaddleResidual,hc,← Complex.ofReal_mul]
  rw [hξ]
  dsimp only [w] at hM hL
  congr 1
  · rw [hM x.a,hM x.b]
    simp only [ξ,w,s,interpolatedCountMean,Complex.ofReal_div,Complex.ofReal_sub,
      Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one]
  · funext k
    rw [hL x.a (selected k),hL x.b (selected k)]
    simp only [← Complex.ofReal_mul,complexAxisLoad_ofReal]
    simp only [ξ,w,s,mixedSpatialLoad,Complex.ofReal_div,
      Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one]
    split_ifs <;> simp

private theorem analyticAt_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} {u : E} {f : ι → E → ℂ} (S : Finset ι)
    (h : ∀ i ∈ S, AnalyticAt ℂ (f i) u) : AnalyticAt ℂ (fun z => ∑ i ∈ S, f i z) u :=
  (ContDiffAt.sum (fun i hi => (h i hi).contDiffAt (n:=ω))).analyticAt

private theorem analyticAt_complexAxisTilt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E} {v s : E → ℂ} (hv : AnalyticAt ℂ v u) (hs : AnalyticAt ℂ s u) (d n : ℕ)
    (h : ∀ i ∈ range d, 1-Complex.exp (v u*((n:ℂ)+i-s u+1)) ≠ 0) :
    AnalyticAt ℂ (fun z => complexAxisTilt d n (v z) (s z)) u := by
  apply hv.mul
  apply analyticAt_sum
  intro i hi
  have hh : AnalyticAt ℂ (fun z => v z*((n:ℂ)+i-s z+1)) u :=
    hv.mul ((analyticAt_const.sub hs).add analyticAt_const)
  exact (complexDensity_analyticAt (h i hi)).comp (f:=fun z : E => v z*((n:ℂ)+i-s z+1)) hh

private theorem analyticAt_complexAxisLoad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E} {v s : E → ℂ} (hv : AnalyticAt ℂ v u) (hs : AnalyticAt ℂ s u) (d n : ℕ)
    (h₀ : ∀ i ∈ range d, 1-Complex.exp (v u*((i:ℂ)+1)) ≠ 0)
    (h₁ : ∀ i ∈ range d, 1-Complex.exp (v u*((n:ℂ)+i-s u+1)) ≠ 0) :
    AnalyticAt ℂ (fun z => complexAxisLoad d n (v z) (s z)) u := by
  unfold complexAxisLoad
  apply analyticAt_sum
  intro i hi
  have hq : AnalyticAt ℂ (fun z => (n:ℂ)+i-s z+1) u := (analyticAt_const.sub hs).add analyticAt_const
  have hd (c : ℂ) : AnalyticAt ℂ (fun z => v z*c) u := hv.mul analyticAt_const
  have he : AnalyticAt ℂ (fun z => v z*((n:ℂ)+i-s z+1)) u := hv.mul hq
  have hC₀ := (complexDensity_analyticAt (h₀ i hi)).comp (f:=fun z : E => v z*((i:ℂ)+1)) (hd _)
  have hC₁ := (complexDensity_analyticAt (h₁ i hi)).comp (f:=fun z : E => v z*((n:ℂ)+i-s z+1)) he
  exact (analyticAt_const.mul hC₀).sub (hq.mul hC₁)

private theorem analyticAt_complexColorMean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r d : ℕ} {u : E} {w : E → Fin (r+2) → ℂ} {ξ : E → ℂ}
    (hw : AnalyticAt ℂ w u) (hξ : AnalyticAt ℂ ξ u) (a : PositiveAlphabet r d → ℂ)
    (h : ∀ i : PositiveAlphabet r d, 1-Complex.exp (ξ u+complexColorLog (w u) i) ≠ 0) :
    AnalyticAt ℂ (fun z => complexColorMean a (w z) (ξ z)) u := by
  unfold complexColorMean
  apply analyticAt_sum
  intro i _
  have hlog : AnalyticAt ℂ (fun z => complexColorLog (w z) i) u := by
    unfold complexColorLog
    exact analyticAt_sum _ fun k _ => analyticAt_const.mul ((analyticAt_pi_iff.mp hw) k)
  have harg : AnalyticAt ℂ (fun z => ξ z+complexColorLog (w z) i) u := hξ.add hlog
  have hD := (complexDensity_analyticAt (h i)).comp (f:=fun z : E => ξ z+complexColorLog (w z) i) harg
  exact analyticAt_const.mul hD

/-- The genuine complex stationary equations are analytic locally
at every point where their individual Euler factors are admissible. -/
theorem analyticAt_complexEmptyCountResidual {r l : ℕ} (x : Configuration r)
    (chart : (Fin l → ℂ) → (Fin (r+2) → ℂ)) (selected : Fin l → Fin (r+2)) (scale : Fin l → ℝ)
    (u : (ℂ × (Fin l → ℂ)) × (ℂ × (Fin l → ℂ))) (hchart : AnalyticAt ℂ chart u.2.2)
    (h : let w := chart u.2.2
         let s := (x.scale:ℂ)*u.2.1
         let ξ := (1-u.1.1)*complexAxisTilt x.a x.b (w 0) s+u.1.1*complexAxisTilt x.b x.a (w 0) s
         (∀ i ∈ range x.b, 1-Complex.exp (w 0*((i:ℂ)+1)) ≠ 0) ∧
         (∀ i ∈ range x.a, 1-Complex.exp (w 0*((x.b:ℂ)+i-s+1)) ≠ 0) ∧
         (∀ i ∈ range x.b, 1-Complex.exp (w 0*((x.a:ℂ)+i-s+1)) ≠ 0) ∧
         (∀ i : PositiveAlphabet r x.a, 1-Complex.exp (ξ+complexColorLog w i) ≠ 0) ∧
         (∀ i : PositiveAlphabet r x.b, 1-Complex.exp (ξ+complexColorLog w i) ≠ 0)) :
    AnalyticAt ℂ (complexEmptyCountResidual x chart selected scale) u := by
  let θ (z : (ℂ × (Fin l → ℂ)) × (ℂ × (Fin l → ℂ))) := z.1.1
  let w (z : (ℂ × (Fin l → ℂ)) × (ℂ × (Fin l → ℂ))) := chart z.2.2
  let v (z : (ℂ × (Fin l → ℂ)) × (ℂ × (Fin l → ℂ))) := w z 0
  let s (z : (ℂ × (Fin l → ℂ)) × (ℂ × (Fin l → ℂ))) := (x.scale:ℂ)*z.2.1
  let ξ z := (1-θ z)*complexAxisTilt x.a x.b (v z) (s z)+θ z*complexAxisTilt x.b x.a (v z) (s z)
  have hθ : AnalyticAt ℂ θ u := analyticAt_fst.comp analyticAt_fst
  have hθ' : AnalyticAt ℂ (fun z => 1-θ z) u := analyticAt_const.sub hθ
  have hArg : AnalyticAt ℂ (fun z : (ℂ × (Fin l → ℂ)) × (ℂ × (Fin l → ℂ)) => z.2.2) u :=
    analyticAt_snd.comp analyticAt_snd
  have hw : AnalyticAt ℂ w u :=
    hchart.comp (f:=fun z : (ℂ × (Fin l → ℂ)) × (ℂ × (Fin l → ℂ)) => z.2.2) hArg
  have hv : AnalyticAt ℂ v u := (analyticAt_pi_iff.mp hw) 0
  have hs : AnalyticAt ℂ s u := analyticAt_const.mul (analyticAt_fst.comp analyticAt_snd)
  have hξ : AnalyticAt ℂ ξ u := (hθ'.mul (analyticAt_complexAxisTilt hv hs x.a x.b h.2.1)).add
    (hθ.mul (analyticAt_complexAxisTilt hv hs x.b x.a h.2.2.1))
  have hP (a : PositiveAlphabet r x.a → ℂ) := analyticAt_complexColorMean hw hξ a h.2.2.2.1
  have hQ (a : PositiveAlphabet r x.b → ℂ) := analyticAt_complexColorMean hw hξ a h.2.2.2.2
  have hA := analyticAt_complexAxisLoad hv hs x.a x.b
    (fun i hi => h.1 i (mem_range.mpr ((mem_range.mp hi).trans_le x.a_le_b))) h.2.1
  have hB := analyticAt_complexAxisLoad hv hs x.b x.a h.1 h.2.2.1
  unfold complexEmptyCountResidual
  apply ContDiffAt.analyticAt
  apply ContDiffAt.prodMk
  · have hCount : AnalyticAt ℂ (fun z : (ℂ × (Fin l → ℂ)) × (ℂ × (Fin l → ℂ)) => z.2.1) u :=
      analyticAt_fst.comp analyticAt_snd
    exact (hCount.sub (((hθ'.mul (hP fun _ => 1)).add (hθ.mul (hQ fun _ => 1))).div_const)).contDiffAt
  · apply contDiffAt_pi.mpr
    intro k
    let j := selected k
    have hh : AnalyticAt ℂ (fun z => if j=0 then
        (1-θ z)*complexAxisLoad x.a x.b (v z) (s z)+θ z*complexAxisLoad x.b x.a (v z) (s z)
          else 0) u := by
      by_cases hj : j=0
      · simp only [hj,ite_true]
        exact (hθ'.mul hA).add (hθ.mul hB)
      · simp only [hj,ite_false]
        exact analyticAt_const
    have hL : AnalyticAt ℂ (fun z : (ℂ × (Fin l → ℂ)) × (ℂ × (Fin l → ℂ)) => z.1.2 k) u :=
      (analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_fst)) k
    exact (((((hh.add (hθ'.mul (hP fun i => i.val.2.val j))).add
      (hθ.mul (hQ fun i => i.val.2.val j))).sub hL)).div_const).contDiffAt

/-- An invertible count-spatial Jacobian gives a holomorphic local
stationary branch in the interpolation parameter and row loads. -/
theorem exists_analytic_mixedSaddle {r l : ℕ} (x : Configuration r)
    (chart : (Fin l → ℂ) → (Fin (r+2) → ℂ)) (selected : Fin l → Fin (r+2)) (scale : Fin l → ℝ)
    (p y : ℂ × (Fin l → ℂ))
    (h : AnalyticAt ℂ (complexEmptyCountResidual x chart selected scale) (p,y))
    (he : complexEmptyCountResidual x chart selected scale (p,y) = 0)
    (hJ : (fderiv ℂ (complexEmptyCountResidual x chart selected scale) (p,y) ∘L
      ContinuousLinearMap.inr ℂ (ℂ × (Fin l → ℂ)) (ℂ × (Fin l → ℂ))).IsInvertible) :
    ∃ Y : (ℂ × (Fin l → ℂ)) → (ℂ × (Fin l → ℂ)), AnalyticAt ℂ Y p ∧ Y p = y ∧
      ∀ᶠ p' in 𝓝 p, complexEmptyCountResidual x chart selected scale (p',Y p') = 0 := by
  let H := h.contDiffAt (n:=ω)
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨H.implicitFunction hω hJ,(H.contDiffAt_implicitFunction hω hJ).analyticAt,
    H.implicitFunction_apply_self hω hJ,?_⟩
  simpa only [he] using H.eventually_apply_implicitFunction hω hJ

end
end Foulkes.FixedScale.Transition
