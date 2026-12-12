import Foulkes.Transition.CountTailExtraction

namespace Foulkes.FixedScale.Transition

open Finset Real Set Foulkes.Finite
open scoped BigOperators Classical
noncomputable section

/-- Geometric means for the positive-color count at a given logarithmic radius. -/
def positiveCountMean {r : ℕ} (d : ℕ) (u : Fin (r+2) → ℝ) (ξ : ℝ) : ℝ :=
  ∑ i : PositiveAlphabet r d,
    exp ξ * positiveWeight u i / (1-exp ξ * positiveWeight u i)

/-- Variance of the positive-color count for the finite product. -/
def positiveCountVariance {r : ℕ} (d : ℕ) (u : Fin (r+2) → ℝ) (ξ : ℝ) : ℝ :=
  ∑ i : PositiveAlphabet r d,
    exp ξ * positiveWeight u i / (1-exp ξ * positiveWeight u i)^2

theorem positiveCountPressure_hasDerivAt {r : ℕ} (d : ℕ) (u : Fin (r+2) → ℝ) (ξ : ℝ)
    (h : ∀ i : PositiveAlphabet r d, exp ξ * positiveWeight u i < 1) :
    HasDerivAt (positiveCountPressure d u) (positiveCountMean d u ξ) ξ := by
  unfold positiveCountPressure positiveCountMean
  apply HasDerivAt.fun_sum
  intro i _
  have he := (hasDerivAt_exp ξ).mul_const (positiveWeight u i)
  have hs := HasDerivAt.const_sub 1 he
  have hd := (hs.log (sub_pos.mpr (h i)).ne').neg
  have hfun : -(fun y : ℝ => log (1-exp y*positiveWeight u i)) =
      (fun y => -log (1-exp y*positiveWeight u i)) := rfl
  simpa only [hfun,neg_div,neg_neg] using hd

theorem positiveCountMean_hasDerivAt {r : ℕ} (d : ℕ) (u : Fin (r+2) → ℝ) (ξ : ℝ)
    (h : ∀ i : PositiveAlphabet r d, exp ξ * positiveWeight u i < 1) :
    HasDerivAt (positiveCountMean d u) (positiveCountVariance d u ξ) ξ := by
  unfold positiveCountMean positiveCountVariance
  apply HasDerivAt.fun_sum
  intro i _
  have he := (hasDerivAt_exp ξ).mul_const (positiveWeight u i)
  have hs := HasDerivAt.const_sub 1 he
  have hd := he.div hs (sub_pos.mpr (h i)).ne'
  convert hd using 1
  ring

/-- A variance bound on the tilted interval gives the quadratic cost of
moving the count radius away from the mean. -/
theorem positiveCountPressure_tilt_le {r : ℕ} (d : ℕ) (u : Fin (r+2) → ℝ)
    {ξ τ V : ℝ} (hτ : 0 ≤ τ) (hV : 0 ≤ V)
    (hconv : ∀ t ∈ Icc ξ (ξ+τ), ∀ i : PositiveAlphabet r d,
      exp t * positiveWeight u i < 1)
    (hbound : ∀ t ∈ Icc ξ (ξ+τ), positiveCountVariance d u t ≤ V) :
    positiveCountPressure d u (ξ+τ)-positiveCountPressure d u ξ ≤
      τ*positiveCountMean d u ξ + τ^2*V := by
  rcases eq_or_lt_of_le hτ with hzero | hτ'
  · simp [← hzero]
  have hcont : ContinuousOn (positiveCountPressure d u) (Icc ξ (ξ+τ)) := by
    intro t ht
    exact (positiveCountPressure_hasDerivAt d u t (hconv t ht)).continuousAt.continuousWithinAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope (positiveCountPressure d u)
    (positiveCountMean d u) (show ξ < ξ+τ by linarith) hcont
    (fun t ht => positiveCountPressure_hasDerivAt d u t (hconv t (Ioo_subset_Icc_self ht)))
  have ht' : Icc ξ t ⊆ Icc ξ (ξ+τ) := Icc_subset_Icc_right ht.2.le
  have hc : ContinuousOn (positiveCountMean d u) (Icc ξ t) := by
    intro j hj
    exact (positiveCountMean_hasDerivAt d u j (hconv j (ht' hj))).continuousAt.continuousWithinAt
  obtain ⟨s,hs,hf⟩ := exists_hasDerivAt_eq_slope (positiveCountMean d u)
    (positiveCountVariance d u) ht.1 hc
    (fun s hs => positiveCountMean_hasDerivAt d u s (hconv s (ht' (Ioo_subset_Icc_self hs))))
  have hh := hbound s (ht' (Ioo_subset_Icc_self hs))
  rw [hf,div_le_iff₀ (sub_pos.mpr ht.1)] at hh
  have htV := mul_le_mul_of_nonneg_left (show t-ξ ≤ τ by linarith [ht.2]) hV
  have hMean : positiveCountMean d u t ≤ positiveCountMean d u ξ + τ*V := by
    linarith only [hh,htV]
  rw [he,show ξ+τ-ξ=τ by ring,div_le_iff₀ hτ'] at hMean
  exact hMean.trans_eq (by ring)

/-- A separation bound for the positive-color Euler atoms controls
the variance by the mean. -/
theorem positiveCountVariance_le_mean_div {r : ℕ} (d : ℕ) (u : Fin (r+2) → ℝ) (ξ : ℝ)
    (hu : ∀ i, 0 ≤ u i) {δ : ℝ} (hδ : 0 < δ)
    (hp : ∀ i : PositiveAlphabet r d, exp ξ*positiveWeight u i ≤ 1-δ) :
    positiveCountVariance d u ξ ≤ positiveCountMean d u ξ/δ := by
  rw [positiveCountVariance,positiveCountMean,sum_div]
  apply sum_le_sum
  intro i _
  have hden : δ ≤ 1-exp ξ*positiveWeight u i := by linarith only [hp i]
  have hx : 0 ≤ exp ξ*positiveWeight u i :=
    mul_nonneg (exp_pos _).le (prod_nonneg fun k _ => pow_nonneg (hu k) _)
  rw [pow_two,← div_div]
  exact div_le_div_of_nonneg_left (div_nonneg hx (hδ.trans_le hden).le) hδ hden

/-- At the stationary count, a one-sided tilt exponentially suppresses
the exact Weyl-extracted endpoint remainder. -/
theorem remainder_stationary_countTail_bound {r n d J : ℕ} (x : Configuration r)
    (u : Fin (r+2) → ℝ) (hu : ∀ i, 0 ≤ u i) {v s τ V : ℝ}
    (hv : v < 0) (h0 : u 0 = exp v) (hs : s < (n:ℝ)+1) (hτ : 0 ≤ τ) (hV : 0 ≤ V)
    (hstationary : positiveCountMean d u (axisCountDeriv v d n s) = s)
    (hconv : ∀ t ∈ Icc (axisCountDeriv v d n s) (axisCountDeriv v d n s+τ),
      ∀ i : PositiveAlphabet r d, exp t * positiveWeight u i < 1)
    (hbound : ∀ t ∈ Icc (axisCountDeriv v d n s) (axisCountDeriv v d n s+τ),
      positiveCountVariance d u t ≤ V) :
    |CountCurve.remainder x n d J| * (∏ i, u i^(x.rows i.succ + weightStaircase (r+2) i)) ≤
      (n-J:ℕ) * exp (axisLogReal v d n s - s*axisCountDeriv v d n s +
        positiveCountPressure d u (axisCountDeriv v d n s) - τ*((J:ℝ)+1-s) + τ^2*V) *
        tailWeylBound u := by
  let ξ := axisCountDeriv v d n s
  have hTilt := positiveCountPressure_tilt_le d u hτ hV hconv hbound
  rw [hstationary] at hTilt
  have hTail := remainder_countTail_bound (J:=J) x u hu hv h0 hs hτ
    (hconv (ξ+τ) ⟨le_add_of_nonneg_right hτ,le_rfl⟩)
  refine hTail.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)) ?_)
  · linarith only [hTilt]
  · exact mul_nonneg (prod_nonneg fun i _ => by linarith [hu i])
      (prod_nonneg fun i _ => prod_nonneg fun j _ => add_nonneg (hu i) (hu j))

end
end Foulkes.FixedScale.Transition
