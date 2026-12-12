import Foulkes.Transition.CountTilt

namespace Foulkes.FixedScale.Transition

open Finset Real Set
open scoped BigOperators Classical
noncomputable section

/-- Count tilt determined by the real zero-color part of the
interpolation. -/
def interpolatedCountTilt (a b : ℕ) (v θ s : ℝ) : ℝ :=
  (1-θ)*axisCountDeriv v a b s + θ*axisCountDeriv v b a s

/-- Mean number of positive-color parts in the interpolated product. -/
def interpolatedCountMean {r : ℕ} (a b : ℕ) (u : Fin (r+2) → ℝ) (θ ξ : ℝ) : ℝ :=
  (1-θ)*positiveCountMean a u ξ + θ*positiveCountMean b u ξ

theorem axisCountDeriv_nonpos {v : ℝ} (hv : v < 0) (d n : ℕ) {s : ℝ}
    (hs : s < (n:ℝ)+1) : axisCountDeriv v d n s ≤ 0 := by
  unfold axisCountDeriv
  exact mul_nonpos_of_nonpos_of_nonneg hv.le (sum_nonneg fun i _ =>
    Color.density_nonneg (mul_neg_of_neg_of_pos hv (by linarith [Nat.cast_nonneg (α:=ℝ) i])))

private theorem axisCountDeriv_continuousAt {v : ℝ} (hv : v < 0) (d n : ℕ) {s : ℝ}
    (hs : s < (n:ℝ)+1) : ContinuousAt (axisCountDeriv v d n) s := by
  unfold axisCountDeriv
  refine continuousAt_const.mul (tendsto_finsetSum _ (fun i _ => ?_))
  have hneg : v*((n:ℝ)+i-s+1) < 0 :=
    mul_neg_of_neg_of_pos hv (by linarith [Nat.cast_nonneg (α:=ℝ) i])
  have harg : ContinuousAt (fun t : ℝ => v*((n:ℝ)+i-t+1)) s := by fun_prop
  change ContinuousAt (binaryDensity ∘ (fun t : ℝ => v*((n:ℝ)+i-t+1))) s
  exact (hasDerivAt_binaryDensity hneg).continuousAt.comp (f:=fun t : ℝ => v*((n:ℝ)+i-t+1)) harg

private theorem positiveCountMean_mono {r d : ℕ} {u : Fin (r+2) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hc : ∀ i : PositiveAlphabet r d, positiveWeight u i < 1)
    {v w : ℝ} (hvw : v ≤ w) (hw : w ≤ 0) :
    positiveCountMean d u v ≤ positiveCountMean d u w := by
  unfold positiveCountMean
  apply sum_le_sum
  intro i _
  have hUi : 0 ≤ positiveWeight u i :=
    prod_nonneg fun k _ => pow_nonneg (hu k) _
  have he := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hvw) hUi
  have h₀ := (mul_le_of_le_one_left hUi (exp_le_one_iff.mpr hw)).trans_lt (hc i)
  exact div_le_div₀ (mul_nonneg (exp_pos w).le hUi) he (sub_pos.mpr h₀) (sub_le_sub_left he _)

/-- For fixed spatial radii, the empty-count equations determine the
real center uniquely whenever the mean at radius one fits the cutoff. -/
theorem existsUnique_stationary_count {r a b : ℕ} (hab : a ≤ b)
    {v θ J : ℝ} (hv : v < 0) (hθ : θ ∈ Icc (0:ℝ) 1) (hJ : 0 ≤ J)
    (hJa : J < (a:ℝ)+1) (u : Fin (r+2) → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hc₀ : ∀ i : PositiveAlphabet r a, positiveWeight u i < 1)
    (hc₁ : ∀ i : PositiveAlphabet r b, positiveWeight u i < 1)
    (hm : interpolatedCountMean a b u θ 0 ≤ J) :
    ∃! s, s ∈ Icc 0 J ∧ s =
      interpolatedCountMean a b u θ (interpolatedCountTilt a b v θ s) := by
  let ξ := interpolatedCountTilt a b v θ
  let F (s : ℝ) := s-interpolatedCountMean a b u θ (ξ s)
  have hJb : J < (b:ℝ)+1 := hJa.trans_le (add_le_add_left (Nat.cast_le.mpr hab) 1)
  have hξ (s : ℝ) (hs : s ∈ Icc 0 J) : ξ s ≤ 0 := by
    apply add_nonpos
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hθ.2)
        (axisCountDeriv_nonpos hv a b (hs.2.trans_lt hJb))
    · exact mul_nonpos_of_nonneg_of_nonpos hθ.1
        (axisCountDeriv_nonpos hv b a (hs.2.trans_lt hJa))
  have hcontξ (s : ℝ) (hs : s ∈ Icc 0 J) : ContinuousAt ξ s := by
    exact (continuousAt_const.mul (axisCountDeriv_continuousAt hv a b (hs.2.trans_lt hJb))).add
      (continuousAt_const.mul (axisCountDeriv_continuousAt hv b a (hs.2.trans_lt hJa)))
  have hmonoξ : AntitoneOn ξ (Icc 0 J) := by
    intro s hs t ht hst
    exact add_le_add
      (mul_le_mul_of_nonneg_left (axisCountDeriv_antitoneOn hv a b
        (mem_Iio.mpr (hs.2.trans_lt hJb)) (mem_Iio.mpr (ht.2.trans_lt hJb)) hst)
        (sub_nonneg.mpr hθ.2))
      (mul_le_mul_of_nonneg_left (axisCountDeriv_antitoneOn hv b a
        (mem_Iio.mpr (hs.2.trans_lt hJa)) (mem_Iio.mpr (ht.2.trans_lt hJa)) hst) hθ.1)
  have hmonoM : MonotoneOn (interpolatedCountMean a b u θ) (Iic 0) := by
    intro x _ y hy hxy
    exact add_le_add
      (mul_le_mul_of_nonneg_left (positiveCountMean_mono hu hc₀ hxy hy) (sub_nonneg.mpr hθ.2))
      (mul_le_mul_of_nonneg_left (positiveCountMean_mono hu hc₁ hxy hy) hθ.1)
  have hcont : ContinuousOn F (Icc 0 J) := by
    intro s hs
    have hc {d : ℕ} (h : ∀ i : PositiveAlphabet r d, positiveWeight u i < 1) :
        ContinuousAt (positiveCountMean d u) (ξ s) := by
      apply (positiveCountMean_hasDerivAt d u (ξ s) ?_).continuousAt
      intro i
      exact (mul_le_of_le_one_left (prod_nonneg fun k _ => pow_nonneg (hu k) _)
        (exp_le_one_iff.mpr (hξ s hs))).trans_lt (h i)
    have hM : ContinuousAt (interpolatedCountMean a b u θ) (ξ s) :=
      (continuousAt_const.mul (hc hc₀)).add (continuousAt_const.mul (hc hc₁))
    exact (continuousAt_id.sub (hM.comp (hcontξ s hs))).continuousWithinAt
  have hF0 : F 0 ≤ 0 := by
    have hM {d : ℕ} (hc : ∀ i : PositiveAlphabet r d, positiveWeight u i < 1) :
        0 ≤ positiveCountMean d u (ξ 0) := by
      unfold positiveCountMean
      apply sum_nonneg
      intro i _
      have hUi : 0 ≤ positiveWeight u i := prod_nonneg fun k _ => pow_nonneg (hu k) _
      apply div_nonneg (mul_nonneg (exp_pos _).le hUi)
      exact (sub_pos.mpr ((mul_le_of_le_one_left hUi
        (exp_le_one_iff.mpr (hξ 0 ⟨le_rfl,hJ⟩))).trans_lt (hc i))).le
    dsimp only [F,interpolatedCountMean]
    exact sub_nonpos.mpr (add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) (hM hc₀))
      (mul_nonneg hθ.1 (hM hc₁)))
  have hFJ : 0 ≤ F J :=
    sub_nonneg.mpr ((hmonoM (hξ J ⟨hJ,le_rfl⟩) (mem_Iic.mpr le_rfl)
      (hξ J ⟨hJ,le_rfl⟩)).trans hm)
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hJ hcont ⟨hF0,hFJ⟩
  refine ⟨s,⟨hs,sub_eq_zero.mp he⟩,fun t ht => ?_⟩
  have hstrict : StrictMonoOn F (Icc 0 J) := by
    intro x hx y hy hxy
    exact (sub_lt_sub_right hxy _).trans_le
      (sub_le_sub_left (hmonoM (hξ y hy) (hξ x hx) (hmonoξ hx hy hxy.le)) _)
  exact hstrict.injOn ht.1 hs (by rw [he]; exact sub_eq_zero.mpr ht.2)

end
end Foulkes.FixedScale.Transition
