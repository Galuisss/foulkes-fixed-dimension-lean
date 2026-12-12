import Foulkes.Transition.CountMajorant
import Foulkes.Transition.CountCenter

namespace Foulkes.FixedScale.Transition

open Finset Real Set CountCurve Foulkes.Finite Foulkes.TailStability
open scoped BigOperators
noncomputable section

/-- The zero-color pressure of the interpolation extended to real counts. -/
def mixedAxisPressure {r : ℕ} (x : Configuration r) (v t s : ℝ) : ℝ :=
  (1-t)*axisLogReal v x.a x.b s+t*axisLogReal v x.b x.a s

private theorem exp_axisSeriesLog_eq_geometricComplete {q : ℂ} (hq : ‖q‖ < 1)
    (d n : ℕ) : Complex.exp (axisSeriesLog q d n) = geometricComplete q d n := by
  have hn (i : ℕ) : q^(i+1) ≠ 1 := by
    intro he
    have hn := congrArg norm he
    rw [norm_pow,norm_one] at hn
    exact (pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero i)).ne hn
  rw [geometricComplete_eq_qBinomial hn,
    show qBinomial q d n = qBinomial q n d by simp [qBinomial,add_comm,mul_comm],
    qBinomial_eq_prod hn]
  simp only [axisSeriesLog,Complex.exp_sub,Complex.exp_sum,← prod_div_distrib,
    Complex.exp_log (sub_ne_zero.mpr (hn _).symm)]

private theorem axisSeriesLog_re_le {v : ℝ} (hv : v < 0) {q : ℂ} (hq : ‖q‖ = exp v)
    (d n j : ℕ) (hjn : j ≤ n) :
    (axisSeriesLog q d (n-j)).re ≤ axisLogReal v d n j := by
  apply exp_le_exp.mp
  rw [← Complex.norm_exp,exp_axisSeriesLog_eq_geometricComplete (hq.trans_lt (exp_lt_one_iff.mpr hv)),
    axisLogReal_nat v d n j hjn]
  exact geometricComplete_norm_le hv d (n-j) hq

/-- Gaussian-binomial positivity dominates the axis factor by the real
pressure, and the axis tangent controls that pressure at every count. -/
theorem norm_axisMixValue_le_tangent {r : ℕ} (x : Configuration r) {v t s : ℝ}
    (hv : v < 0) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hsa : s < (x.a:ℝ)+1) (hsb : s < (x.b:ℝ)+1)
    {q : ℂ} (hq : ‖q‖ = exp v) (j : ℕ) (hja : j ≤ x.a) (hjb : j ≤ x.b) :
    ‖axisMixValue x j t q‖ ≤
      exp (mixedAxisPressure x v t s + ((j:ℝ)-s)*interpolatedCountTilt x.a x.b v t s) := by
  have H {d n : ℕ} (hs : s < (n:ℝ)+1) (hj : j ≤ n) :
      (axisSeriesLog q d (n-j)).re ≤ axisLogReal v d n s + ((j:ℝ)-s)*axisCountDeriv v d n s := by
    have h := axisLogReal_tilt_le hv d n hs ((Nat.cast_le.mpr hj).trans_lt (lt_add_one _))
    refine (axisSeriesLog_re_le hv hq d n j hj).trans ?_
    linarith only [h]
  have h := add_le_add (mul_le_mul_of_nonneg_left (H (d:=x.a) hsb hjb) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (H (d:=x.b) hsa hja) ht)
  rw [axisMixValue,Complex.norm_exp]
  apply exp_le_exp.mpr
  simp only [Complex.add_re,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  refine h.trans_eq ?_
  unfold mixedAxisPressure interpolatedCountTilt
  ring

/-- The complete mixed finite summands have count tails controlled by
one real tilt, with the axis tangent exactly absorbed by the count radius. -/
theorem sum_norm_mixedTerms_tilt_le {r : ℕ} (x : Configuration r)
    (u : Fin (r+2) → ℂ) {v t s τ m : ℝ}
    (hv : v < 0) (hu : ‖u 0‖ = exp v) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hsa : s < (x.a:ℝ)+1) (hsb : s < (x.b:ℝ)+1)
    (S : Finset ℕ) (hS : ∀ j ∈ S, j ≤ x.a ∧ j ≤ x.b ∧ τ*m ≤ τ*j)
    (h₀ : ∀ i : PositiveAlphabet r x.a,
      exp (interpolatedCountTilt x.a x.b v t s+τ)*positiveWeight (fun k => ‖u k‖) i < 1)
    (h₁ : ∀ i : PositiveAlphabet r x.b,
      exp (interpolatedCountTilt x.a x.b v t s+τ)*positiveWeight (fun k => ‖u k‖) i < 1) :
    let ξ := interpolatedCountTilt x.a x.b v t s
    (∑ j ∈ S, ‖axisMixValue x j t (u 0)*MvPolynomial.eval₂Hom Complex.ofRealHom u
        (CountCurve.mixedColorCoeff x j t)‖) ≤
      exp (mixedAxisPressure x v t s-s*ξ + mixedColorPressure x t (fun k => ‖u k‖) (ξ+τ)-τ*m) := by
  dsimp only
  let ξ := interpolatedCountTilt x.a x.b v t s
  let A := mixedAxisPressure x v t s
  let f (j : ℕ) := ‖MvPolynomial.eval₂Hom Complex.ofRealHom u (CountCurve.mixedColorCoeff x j t)‖
  calc
    _ ≤ ∑ j ∈ S, exp (A-s*ξ)*(exp (ξ*j)*f j) := by
      apply sum_le_sum
      intro j hj
      rw [norm_mul,← mul_assoc,← exp_add,show A-s*ξ+ξ*j = A+((j:ℝ)-s)*ξ by ring]
      exact mul_le_mul_of_nonneg_right
        (norm_axisMixValue_le_tangent x hv ht ht' hsa hsb hu j (hS j hj).1 (hS j hj).2.1)
        (norm_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum,show A-s*ξ+mixedColorPressure x t (fun k => ‖u k‖) (ξ+τ)-τ*m =
        (A-s*ξ)+(mixedColorPressure x t (fun k => ‖u k‖) (ξ+τ)-τ*m) by ring,exp_add]
      exact mul_le_mul_of_nonneg_left (sum_norm_mixedColorCoeff_tilt_le x u t ht ht' ξ τ m S
        (fun j hj => (hS j hj).2.2) h₀ h₁) (exp_pos _).le

private theorem positiveCountPressure_signed_tilt_le {r d : ℕ} (u : Fin (r+2) → ℝ)
    (hu : ∀ i, 0 ≤ u i) (ξ τ V : ℝ)
    (hconv : ∀ y ∈ Icc (0:ℝ) 1, ∀ i : PositiveAlphabet r d,
      exp (ξ+τ*y)*positiveWeight u i < 1)
    (hvar : ∀ y ∈ Icc (0:ℝ) 1, positiveCountVariance d u (ξ+τ*y) ≤ V) :
    positiveCountPressure d u (ξ+τ)-positiveCountPressure d u ξ ≤
      τ*positiveCountMean d u ξ+τ^2*V := by
  let B (y : ℝ) := ξ+τ*y
  let G (y : ℝ) := τ*positiveCountMean d u (B y)
  let F (y : ℝ) := positiveCountPressure d u (B y)-G 0*y
  have hB (y : ℝ) : HasDerivAt B τ y := by
    simpa only [id,mul_one] using ((hasDerivAt_id y).const_mul τ).const_add ξ
  have hG (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      HasDerivAt G (τ^2*positiveCountVariance d u (B y)) y := by
    have h := ((positiveCountMean_hasDerivAt d u (B y) (hconv y hy)).comp y (hB y)).const_mul τ
    convert h using 1
    · rfl
    · ring
  have hF (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : HasDerivAt F (G y-G 0) y := by
    have h := ((positiveCountPressure_hasDerivAt d u (B y) (hconv y hy)).comp y (hB y)).sub
      ((hasDerivAt_id y).const_mul (G 0))
    convert h using 1
    · rfl
    · dsimp only [G]
      ring
  have hvar0 (y : ℝ) : 0 ≤ positiveCountVariance d u (B y) := by
    unfold positiveCountVariance
    apply sum_nonneg
    intro i _
    have hP : 0 ≤ positiveWeight u i := prod_nonneg fun k _ => pow_nonneg (hu k) _
    positivity
  have hGBound (y : ℝ) (hy : y ∈ Ico (0:ℝ) 1) : ‖G y-G 0‖ ≤ τ^2*V := by
    have hb := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun y hy => (hG y hy).hasDerivWithinAt)
      (fun y (hy : y ∈ Ico (0:ℝ) 1) => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg τ) (hvar0 y))]
        exact mul_le_mul_of_nonneg_left (hvar y (Ico_subset_Icc_self hy)) (sq_nonneg τ))
      y (Ico_subset_Icc_self hy)
    rw [sub_zero] at hb
    exact hb.trans (mul_le_of_le_one_right (mul_nonneg (sq_nonneg τ)
      ((hvar0 y).trans (hvar y (Ico_subset_Icc_self hy)))) hy.2.le)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun y hy => (hF y hy).hasDerivWithinAt) hGBound
  rw [Real.norm_eq_abs] at h
  have h' := (le_abs_self _).trans h
  simp only [F,G,B,mul_one,mul_zero,add_zero,sub_zero] at h'
  linarith only [h']

/-- The stationary count absorbs the first-order change in pressure,
giving a two-sided tail estimate for the complete mixed interpolation. -/
theorem sum_norm_mixedTerms_stationary_le {r : ℕ} (x : Configuration r)
    (u : Fin (r+2) → ℂ) {v t s τ m V₀ V₁ : ℝ}
    (hv : v < 0) (hu : ‖u 0‖ = exp v) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hsa : s < (x.a:ℝ)+1) (hsb : s < (x.b:ℝ)+1)
    (S : Finset ℕ) (hS : ∀ j ∈ S, j ≤ x.a ∧ j ≤ x.b ∧ τ*m ≤ τ*j)
    (hstationary : interpolatedCountMean x.a x.b (fun k => ‖u k‖) t
      (interpolatedCountTilt x.a x.b v t s) = s)
    (h₀ : ∀ y ∈ Icc (0:ℝ) 1, ∀ i : PositiveAlphabet r x.a,
      exp (interpolatedCountTilt x.a x.b v t s+τ*y)*positiveWeight (fun k => ‖u k‖) i < 1)
    (h₁ : ∀ y ∈ Icc (0:ℝ) 1, ∀ i : PositiveAlphabet r x.b,
      exp (interpolatedCountTilt x.a x.b v t s+τ*y)*positiveWeight (fun k => ‖u k‖) i < 1)
    (hvar₀ : ∀ y ∈ Icc (0:ℝ) 1, positiveCountVariance x.a (fun k => ‖u k‖)
      (interpolatedCountTilt x.a x.b v t s+τ*y) ≤ V₀)
    (hvar₁ : ∀ y ∈ Icc (0:ℝ) 1, positiveCountVariance x.b (fun k => ‖u k‖)
      (interpolatedCountTilt x.a x.b v t s+τ*y) ≤ V₁) :
    let ξ := interpolatedCountTilt x.a x.b v t s
    (∑ j ∈ S, ‖axisMixValue x j t (u 0)*MvPolynomial.eval₂Hom Complex.ofRealHom u
        (CountCurve.mixedColorCoeff x j t)‖) ≤
      exp (mixedAxisPressure x v t s-s*ξ + mixedColorPressure x t (fun k => ‖u k‖) ξ -
        τ*(m-s)+τ^2*((1-t)*V₀+t*V₁)) := by
  dsimp only
  let ξ := interpolatedCountTilt x.a x.b v t s
  let ρ := fun k => ‖u k‖
  have hEnd : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  refine (sum_norm_mixedTerms_tilt_le x u hv hu ht ht' hsa hsb S hS
    (by simpa only [mul_one] using h₀ 1 hEnd) (by simpa only [mul_one] using h₁ 1 hEnd)).trans ?_
  have h₀' := positiveCountPressure_signed_tilt_le ρ (fun _ => norm_nonneg _) ξ τ V₀ h₀ hvar₀
  have h₁' := positiveCountPressure_signed_tilt_le ρ (fun _ => norm_nonneg _) ξ τ V₁ h₁ hvar₁
  have h := add_le_add (mul_le_mul_of_nonneg_left h₀' (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left h₁' ht)
  apply exp_le_exp.mpr
  change mixedAxisPressure x v t s-s*ξ + mixedColorPressure x t ρ (ξ+τ)-τ*m ≤
    mixedAxisPressure x v t s-s*ξ + mixedColorPressure x t ρ ξ-τ*(m-s)+τ^2*((1-t)*V₀+t*V₁)
  change (1-t)*positiveCountMean x.a ρ ξ+t*positiveCountMean x.b ρ ξ = s at hstationary
  unfold mixedColorPressure
  linarith only [h, congrArg (τ*·) hstationary]

end
end Foulkes.FixedScale.Transition
