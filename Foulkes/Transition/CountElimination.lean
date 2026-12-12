import Foulkes.Transition.MixedLoadJacobian
import Mathlib.Analysis.Calculus.ImplicitContDiff

namespace Foulkes.FixedScale.Transition

open Finset Real Filter Topology
open scoped BigOperators Classical ContDiff
noncomputable section

/-- The curvature opposing changes of the real count center in the
zero-color Gaussian binomial. -/
def axisCenterCurvature (d n : ℕ) (v s : ℝ) : ℝ :=
  v^2*∑ i ∈ range d, binaryCurvature (v*((n:ℝ)+i-s+1))

theorem axisCenterCurvature_nonneg (d n : ℕ) (v s : ℝ) :
    0 ≤ axisCenterCurvature d n v s := by
  unfold axisCenterCurvature binaryCurvature
  exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => by positivity)

theorem axisCountDeriv_hasDerivAt_count {v : ℝ} (hv : v < 0) (d n : ℕ) {s : ℝ}
    (hs : s < (n:ℝ)+1) :
    HasDerivAt (axisCountDeriv v d n) (-axisCenterCurvature d n v s) s := by
  have h (i : ℕ) : HasDerivAt (fun t => binaryDensity (v*((n:ℝ)+i-t+1)))
      (-v*binaryCurvature (v*((n:ℝ)+i-s+1))) s := by
    have hi : 0 < (n:ℝ)+i-s+1 := by linarith only [hs,Nat.cast_nonneg (α:=ℝ) i]
    have harg : HasDerivAt (fun t => v*((n:ℝ)+i-t+1)) (-v) s := by
      simpa using ((((hasDerivAt_const s ((n:ℝ)+i)).sub (hasDerivAt_id s)).add_const 1).const_mul v)
    have he := (hasDerivAt_binaryDensity (mul_neg_of_neg_of_pos hv hi)).comp s harg
    exact he.congr_deriv (mul_comm _ _)
  have hsum := HasDerivAt.fun_sum (u:=range d) (fun i _ => h i)
  refine (hsum.const_mul v).congr_deriv ?_
  unfold axisCenterCurvature
  simp only [← mul_sum]
  ring

/-- The real count root has a scalar derivative bounded below by one,
even when the spatial coordinates approach their singular radii. -/
theorem hasDerivAt_countResidual {r a b : ℕ} (u : Fin (r+2) → ℝ) (v t s : ℝ)
    (hv : v < 0) (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : ∀ i, 0 ≤ u i)
    (hsa : s < (a:ℝ)+1) (hsb : s < (b:ℝ)+1)
    (h₀ : ∀ i : PositiveAlphabet r a, exp (interpolatedCountTilt a b v t s)*positiveWeight u i < 1)
    (h₁ : ∀ i : PositiveAlphabet r b, exp (interpolatedCountTilt a b v t s)*positiveWeight u i < 1) :
    let ξ := interpolatedCountTilt a b v t s
    let V := (1-t)*positiveCountVariance a u ξ+t*positiveCountVariance b u ξ
    let C := (1-t)*axisCenterCurvature a b v s+t*axisCenterCurvature b a v s
    1 ≤ 1+V*C ∧ HasDerivAt
      (fun s => s-interpolatedCountMean a b u t (interpolatedCountTilt a b v t s))
      (1+V*C) s := by
  dsimp only
  let ξ := interpolatedCountTilt a b v t
  let V := (1-t)*positiveCountVariance a u (ξ s)+t*positiveCountVariance b u (ξ s)
  let C := (1-t)*axisCenterCurvature a b v s+t*axisCenterCurvature b a v s
  have hV (d : ℕ) : 0 ≤ positiveCountVariance d u (ξ s) := by
    unfold positiveCountVariance
    apply sum_nonneg
    intro i _
    exact div_nonneg (mul_nonneg (exp_pos _).le (prod_nonneg fun j _ => pow_nonneg (hu j) _)) (sq_nonneg _)
  have hC : 0 ≤ C := add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (axisCenterCurvature_nonneg _ _ _ _))
    (mul_nonneg ht (axisCenterCurvature_nonneg _ _ _ _))
  have hV' : 0 ≤ V := add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (hV _)) (mul_nonneg ht (hV _))
  refine ⟨le_add_of_nonneg_right (mul_nonneg hV' hC),?_⟩
  have hξ : HasDerivAt ξ (-C) s := by
    have h := ((axisCountDeriv_hasDerivAt_count hv a b hsb).const_mul (1-t)).add
      ((axisCountDeriv_hasDerivAt_count hv b a hsa).const_mul t)
    refine h.congr_deriv ?_
    unfold C
    ring
  have hMean : HasDerivAt (interpolatedCountMean a b u t) V (ξ s) := by
    exact ((positiveCountMean_hasDerivAt a u (ξ s) h₀).const_mul (1-t)).add
      ((positiveCountMean_hasDerivAt b u (ξ s) h₁).const_mul t)
  have h := (hasDerivAt_id s).fun_sub (hMean.comp s hξ)
  exact h.congr_deriv (by ring)

/-- The scalar count equation as a function of the spatial logs and
the real count center. -/
def countCenterResidual {r : ℕ} (a b : ℕ) (t : ℝ) (z : (Fin (r+2) → ℝ) × ℝ) : ℝ :=
  z.2-interpolatedCountMean a b (fun k => exp (z.1 k)) t (interpolatedCountTilt a b (z.1 0) t z.2)

private theorem binaryDensity_analyticAt_neg {z : ℝ} (hz : z < 0) : AnalyticAt ℝ binaryDensity z :=
  analyticAt_rexp.div (analyticAt_const.sub analyticAt_rexp) (sub_pos.mpr (exp_lt_one_iff.mpr hz)).ne'

private theorem analyticAt_countCenterResidual {r a b : ℕ} (t : ℝ) (w : Fin (r+2) → ℝ) (s : ℝ)
    (hw : w 0 < 0) (hsa : s < (a:ℝ)+1) (hsb : s < (b:ℝ)+1)
    (h₀ : ∀ i : PositiveAlphabet r a, interpolatedCountTilt a b (w 0) t s+positiveSpatialLog i w < 0)
    (h₁ : ∀ i : PositiveAlphabet r b, interpolatedCountTilt a b (w 0) t s+positiveSpatialLog i w < 0) :
    AnalyticAt ℝ (countCenterResidual a b t) (w,s) := by
  let W (z : (Fin (r+2) → ℝ) × ℝ) := z.1
  let S (z : (Fin (r+2) → ℝ) × ℝ) := z.2
  let v (z : (Fin (r+2) → ℝ) × ℝ) := z.1 0
  let ξ (z : (Fin (r+2) → ℝ) × ℝ) := interpolatedCountTilt a b (v z) t (S z)
  have hW : AnalyticAt ℝ W (w,s) := analyticAt_fst
  have hS : AnalyticAt ℝ S (w,s) := analyticAt_snd
  have hv : AnalyticAt ℝ v (w,s) := (analyticAt_pi_iff.mp hW) 0
  have hA (d n : ℕ) (hn : s < (n:ℝ)+1) :
      AnalyticAt ℝ (fun z => axisCountDeriv (v z) d n (S z)) (w,s) := by
    unfold axisCountDeriv
    apply hv.mul
    apply ContDiffAt.analyticAt
    apply ContDiffAt.sum
    intro i _
    let f (z : (Fin (r+2) → ℝ) × ℝ) := v z*((n:ℝ)+i-S z+1)
    have harg : AnalyticAt ℝ f (w,s) := hv.mul ((analyticAt_const.sub hS).add analyticAt_const)
    have hsign : f (w,s) < 0 := mul_neg_of_neg_of_pos hw (by linarith only [hn,Nat.cast_nonneg (α:=ℝ) i])
    exact ((binaryDensity_analyticAt_neg hsign).comp (f:=f) harg).contDiffAt
  have hξ : AnalyticAt ℝ ξ (w,s) :=
    (analyticAt_const.mul (hA a b hsb)).add (analyticAt_const.mul (hA b a hsa))
  have hMean {d : ℕ} (hd : ∀ i : PositiveAlphabet r d, ξ (w,s)+positiveSpatialLog i w < 0) :
      AnalyticAt ℝ (fun z => positiveCountMean d (fun k => exp (W z k)) (ξ z)) (w,s) := by
    have he (z : (Fin (r+2) → ℝ) × ℝ) :
        positiveCountMean d (fun k => exp (W z k)) (ξ z) =
          ∑ i : PositiveAlphabet r d, binaryDensity (ξ z+positiveSpatialLog i (W z)) := by
      simp only [positiveCountMean,binaryDensity,exp_add,exp_positiveSpatialLog]
    simp only [he]
    apply ContDiffAt.analyticAt
    apply ContDiffAt.sum
    intro i _
    let f (z : (Fin (r+2) → ℝ) × ℝ) := ξ z+positiveSpatialLog i (W z)
    have hlog := ((positiveSpatialLog i).analyticAt w).comp (f:=W) hW
    have hf : AnalyticAt ℝ f (w,s) := hξ.add hlog
    exact ((binaryDensity_analyticAt_neg (hd i)).comp (f:=f) hf).contDiffAt
  exact hS.sub ((analyticAt_const.mul (hMean h₀)).add (analyticAt_const.mul (hMean h₁)))

/-- The actual scalar count equation can be eliminated analytically
near every real admissible interior root. -/
theorem exists_analytic_countCenter {r a b : ℕ} (t : ℝ) (w : Fin (r+2) → ℝ) (s : ℝ)
    (hw : w 0 < 0) (hsa : s < (a:ℝ)+1) (hsb : s < (b:ℝ)+1)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h₀ : ∀ i : PositiveAlphabet r a, interpolatedCountTilt a b (w 0) t s+positiveSpatialLog i w < 0)
    (h₁ : ∀ i : PositiveAlphabet r b, interpolatedCountTilt a b (w 0) t s+positiveSpatialLog i w < 0)
    (he : countCenterResidual a b t (w,s) = 0) :
    ∃ f : (Fin (r+2) → ℝ) → ℝ, AnalyticAt ℝ f w ∧ f w = s ∧
      ∀ᶠ u in 𝓝 w, countCenterResidual a b t (u,f u) = 0 := by
  let L := countCenterResidual (r:=r) a b t
  have hA := analyticAt_countCenterResidual t w s hw hsa hsb h₀ h₁
  let D := fderiv ℝ L (w,s) ∘L ContinuousLinearMap.inr ℝ (Fin (r+2) → ℝ) ℝ
  let ξ := interpolatedCountTilt a b (w 0) t s
  have hE {d : ℕ} (hd : ∀ i : PositiveAlphabet r d, ξ+positiveSpatialLog i w < 0)
      (i : PositiveAlphabet r d) : exp ξ*positiveWeight (fun k => exp (w k)) i < 1 := by
    rw [← exp_positiveSpatialLog,← exp_add]
    exact exp_lt_one_iff.mpr (hd i)
  obtain ⟨hp,hd⟩ := hasDerivAt_countResidual (fun k => exp (w k)) (w 0) t s hw ht ht'
    (fun _ => (exp_pos _).le) hsa hsb (hE h₀) (hE h₁)
  let q := 1+((1-t)*positiveCountVariance a (fun k => exp (w k)) ξ+
       t*positiveCountVariance b (fun k => exp (w k)) ξ)*
    ((1-t)*axisCenterCurvature a b (w 0) s+t*axisCenterCurvature b a (w 0) s)
  have hline : HasFDerivAt (fun z : ℝ => (w,z)) (ContinuousLinearMap.inr ℝ (Fin (r+2) → ℝ) ℝ) s := by
    have H := (ContinuousLinearMap.inr ℝ (Fin (r+2) → ℝ) ℝ).hasFDerivAt (x:=s)
    simpa using H.const_add (w,0)
  have hD : HasFDerivAt (fun z : ℝ => L (w,z)) D s := hA.differentiableAt.hasFDerivAt.comp s hline
  have hder : HasDerivAt (fun z : ℝ => L (w,z)) q s := hd
  have hinv : D.IsInvertible := by
    have hq : q ≠ 0 := (zero_lt_one.trans_le hp).ne'
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 q hq),?_⟩
    rw [hD.unique hder.hasFDerivAt]
    apply ContinuousLinearMap.ext
    intro z
    simp [ContinuousLinearEquiv.unitsEquivAut_apply,smul_eq_mul]
  let H := hA.contDiffAt (n:=ω)
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨H.implicitFunction hω hinv,(H.contDiffAt_implicitFunction hω hinv).analyticAt,
    H.implicitFunction_apply_self hω hinv,?_⟩
  simpa only [he] using H.eventually_apply_implicitFunction hω hinv

end
end Foulkes.FixedScale.Transition
