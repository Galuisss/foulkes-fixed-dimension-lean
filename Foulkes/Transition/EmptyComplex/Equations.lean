import Foulkes.Transition.ComplexSaddle
import Foulkes.Transition.CountSpatialSymmetry

namespace Foulkes.FixedScale.Transition.EmptyComplex

open Finset
open scoped BigOperators Classical
noncomputable section

/-- The mixed zero-color count tilt in logarithmic coordinates. -/
def tilt (a b : ℕ) (t : ℝ) (v s : ℂ) : ℂ :=
  (1-(t:ℂ))*complexAxisTilt a b v s+t*complexAxisTilt b a v s

/-- The mixed positive-color count mean in logarithmic coordinates. -/
def mean {r : ℕ} (a b : ℕ) (t : ℝ) (p : Fin (r+2) → ℂ) (ξ : ℂ) : ℂ :=
  (1-(t:ℂ))*complexPositiveCountMean a (fun i => Complex.exp (p i)) (Complex.exp ξ) +
    t*complexPositiveCountMean b (fun i => Complex.exp (p i)) (Complex.exp ξ)

/-- The scalar update after eliminating the zero-color tilt. -/
def update {r : ℕ} (a b : ℕ) (t : ℝ) (z : (Fin (r+2) → ℂ) × ℂ) : ℂ :=
  mean a b t z.1 (tilt a b t (z.1 0) z.2)

private theorem exp_colorLog {r d : ℕ} (p : Fin (r+2) → ℂ) (ξ : ℂ)
    (i : PositiveAlphabet r d) :
    Complex.exp (ξ+complexColorLog p i) = Complex.exp ξ*positiveWeight (fun k => Complex.exp (p k)) i := by
  simp only [complexColorLog,positiveWeight,Complex.exp_add,Complex.exp_sum,Complex.exp_nat_mul]

theorem colorLog_re {r d : ℕ} (p : Fin (r+2) → ℂ) (i : PositiveAlphabet r d) :
    (complexColorLog p i).re = positiveSpatialLog i (fun j => (p j).re) := by
  rw [complexColorLog,positiveSpatialLog_apply]
  change Complex.reCLM _ = _
  rw [map_sum]
  simp [Complex.mul_re]

theorem mean_eq_sum {r : ℕ} (a b : ℕ) (t : ℝ) (p : Fin (r+2) → ℂ) (ξ : ℂ) :
    mean a b t p ξ =
      (1-(t:ℂ))*(∑ i : PositiveAlphabet r a, Complex.exp (ξ+complexColorLog p i) /
        (1-Complex.exp (ξ+complexColorLog p i))) +
      t*(∑ i : PositiveAlphabet r b, Complex.exp (ξ+complexColorLog p i) /
        (1-Complex.exp (ξ+complexColorLog p i))) := by
  simp only [mean,complexPositiveCountMean,exp_colorLog]

theorem tilt_ofReal (a b : ℕ) (t v s : ℝ) :
    tilt a b t (v:ℂ) s = (interpolatedCountTilt a b v t s:ℂ) := by
  have h (d n : ℕ) : complexAxisTilt d n (v:ℂ) s = (axisCountDeriv v d n s:ℂ) := by
    rw [complexAxisTilt,axisCountDeriv,Complex.ofReal_mul,Complex.ofReal_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    change Complex.exp ((v:ℂ)*((n:ℂ)+i-s+1))/(1-Complex.exp ((v:ℂ)*((n:ℂ)+i-s+1))) =
      (binaryDensity (v*((n:ℝ)+i-s+1)):ℂ)
    push_cast [binaryDensity,Complex.ofReal_exp]
    rfl
  simp [tilt,interpolatedCountTilt,h]

theorem mean_ofReal {r : ℕ} (a b : ℕ) (t : ℝ) (p : Fin (r+2) → ℝ) (ξ : ℝ) :
    mean a b t (fun i => (p i:ℂ)) (ξ:ℂ) =
      (interpolatedCountMean a b (fun i => Real.exp (p i)) t ξ:ℂ) := by
  simp [mean,interpolatedCountMean,complexPositiveCountMean,positiveCountMean,
    positiveWeight,Complex.ofReal_exp]

theorem update_ofReal {r : ℕ} (a b : ℕ) (t : ℝ) (p : Fin (r+2) → ℝ) (s : ℝ) :
    update a b t ((fun i => (p i:ℂ)),s) =
      (interpolatedCountMean a b (fun i => Real.exp (p i)) t
        (interpolatedCountTilt a b (p 0) t s):ℂ) := by
  rw [update,tilt_ofReal,mean_ofReal]

theorem tilt_relabel {r : ℕ} (a b : ℕ) (t : ℝ) (σ : Equiv.Perm (Fin (r+1)))
    (p : Fin (r+2) → ℂ) (s : ℂ) :
    tilt a b t ((p ∘ Spatial.extend σ) 0) s = tilt a b t (p 0) s := rfl

theorem mean_relabel {r : ℕ} (a b : ℕ) (t : ℝ) (σ : Equiv.Perm (Fin (r+1)))
    (p : Fin (r+2) → ℂ) (ξ : ℂ) :
    mean a b t (p ∘ Spatial.extend σ) ξ = mean a b t p ξ := by
  simp only [mean,show (fun i => Complex.exp ((p ∘ Spatial.extend σ) i)) =
    (fun i => Complex.exp (p i)) ∘ Spatial.extend σ from rfl,complexPositiveCountMean_relabel]

theorem update_relabel {r : ℕ} (a b : ℕ) (t : ℝ) (σ : Equiv.Perm (Fin (r+1)))
    (p : Fin (r+2) → ℂ) (s : ℂ) :
    update a b t (p ∘ Spatial.extend σ,s) = update a b t (p,s) := by
  simpa only [update,tilt_relabel] using mean_relabel a b t σ p (tilt a b t (p 0) s)

/-- Negative real log-activity keeps all geometric denominators off zero. -/
theorem one_sub_cexp_ne_zero {q : ℂ} (hq : q.re < 0) : 1-Complex.exp q ≠ 0 := by
  intro h
  have he := congrArg norm (sub_eq_zero.mp h)
  rw [norm_one,Complex.norm_exp] at he
  exact (Real.exp_lt_one_iff.mpr hq).ne he.symm

theorem analyticAt_tilt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E} {v s : E → ℂ} (hv : AnalyticAt ℂ v u) (hs : AnalyticAt ℂ s u)
    (a b : ℕ) (t : ℝ)
    (ha : ∀ i ∈ range a, (v u*((b:ℂ)+i-s u+1)).re < 0)
    (hb : ∀ i ∈ range b, (v u*((a:ℂ)+i-s u+1)).re < 0) :
    AnalyticAt ℂ (fun z => tilt a b t (v z) (s z)) u := by
  have hsum (d n : ℕ) (h : ∀ i ∈ range d, (v u*((n:ℂ)+i-s u+1)).re < 0) :
      AnalyticAt ℂ (fun z => complexAxisTilt d n (v z) (s z)) u := by
    apply hv.mul
    apply ContDiffAt.analyticAt
    apply ContDiffAt.sum
    intro i hi
    let q (z : E) := v z*((n:ℂ)+i-s z+1)
    have hq : AnalyticAt ℂ q u := hv.mul ((analyticAt_const.sub hs).add analyticAt_const)
    have he := analyticAt_cexp.comp hq
    exact (he.div (analyticAt_const.sub he) (one_sub_cexp_ne_zero (h i hi))).contDiffAt
  exact (analyticAt_const.mul (hsum a b ha)).add (analyticAt_const.mul (hsum b a hb))

theorem analyticAt_mean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℕ} {u : E} {p : E → Fin (r+2) → ℂ} {ξ : E → ℂ}
    (hp : AnalyticAt ℂ p u) (hξ : AnalyticAt ℂ ξ u) (a b : ℕ) (t : ℝ)
    (ha : ∀ i : PositiveAlphabet r a, (ξ u+complexColorLog (p u) i).re < 0)
    (hb : ∀ i : PositiveAlphabet r b, (ξ u+complexColorLog (p u) i).re < 0) :
    AnalyticAt ℂ (fun z => mean a b t (p z) (ξ z)) u := by
  have hsum (d : ℕ) (h : ∀ i : PositiveAlphabet r d, (ξ u+complexColorLog (p u) i).re < 0) :
      AnalyticAt ℂ (fun z => ∑ i : PositiveAlphabet r d, Complex.exp (ξ z+complexColorLog (p z) i) /
        (1-Complex.exp (ξ z+complexColorLog (p z) i))) u := by
    apply ContDiffAt.analyticAt
    apply ContDiffAt.sum
    intro i _
    have hlog : AnalyticAt ℂ (fun z => complexColorLog (p z) i) u := by
      apply ContDiffAt.analyticAt
      apply ContDiffAt.sum
      intro k _
      exact (analyticAt_const.mul ((analyticAt_pi_iff.mp hp) k)).contDiffAt
    have he := analyticAt_cexp.comp (hξ.add hlog)
    exact (he.div (analyticAt_const.sub he) (one_sub_cexp_ne_zero (h i))).contDiffAt
  simp only [mean_eq_sum]
  exact (analyticAt_const.mul (hsum a ha)).add (analyticAt_const.mul (hsum b hb))

end
end Foulkes.FixedScale.Transition.EmptyComplex
