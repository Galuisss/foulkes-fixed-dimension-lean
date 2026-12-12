import Foulkes.FixedScale.Spatial.Crossing

namespace Foulkes.FixedScale.Spatial
open Real Finset Filter Topology Transition
noncomputable section

theorem density_sep {a b : ℝ} (ha : a < 0) (hb : b < 0)
    (hab : b ≤ a) : exp a*(a-b) ≤ (binaryDensity a-binaryDensity b)*(1+(a-b)) := by
  have hd := sub_nonneg.mpr hab
  have hi := sub_pos.mpr (exp_lt_one_iff.mpr ha)
  have hj := sub_pos.mpr (exp_lt_one_iff.mpr hb)
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (a-b)) (exp_pos b).le
  rw [← exp_add,add_sub_cancel] at he
  have ht : exp a-exp b ≤ binaryDensity a-binaryDensity b := by
    have hs : binaryDensity a-binaryDensity b =
        (exp a-exp b)/((1-exp a)*(1-exp b)) := by
      unfold binaryDensity;field_simp;ring
    rw [hs]
    exact le_div_self (sub_nonneg.mpr (exp_le_exp.mpr hab)) (mul_pos hi hj)
      ((mul_le_of_le_one_left hj.le (sub_le_self _ (exp_pos _).le)).trans (sub_le_self _ (exp_pos _).le))
  linarith only [he,mul_le_mul_of_nonneg_right ht (add_nonneg zero_le_one hd)]

theorem divergence_bound {a b p : ℝ} (ha : a < 0) (hb : b < 0)
    (hp : p ≤ exp a) : p*(a-b)^2 ≤ divergence a b*(1+|a-b|) := by
  wlog h : b ≤ a generalizing a b
  · have h' := le_of_not_ge h
    have he := this hb ha (hp.trans (exp_le_exp.mpr h')) h'
    rw [abs_sub_comm] at he
    unfold divergence at *
    linarith only [he]
  rw [abs_of_nonneg (sub_nonneg.mpr h),divergence]
  linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg (a-b)),
    mul_le_mul_of_nonneg_right (density_sep ha hb h) (sub_nonneg.mpr h)]

theorem divergence_step {a b p D : ℝ} (ha : a < 0) (hb : b < 0)
    (hn : 0 ≤ p) (hp : p ≤ exp a) (hD : D ≤ |a-b|) (h₀ : 0 ≤ D) :
    p*D^2 ≤ divergence a b*(1+D) := by
  have ht := divergence_bound ha hb hp
  have he : D^2*(1+|a-b|) ≤ (a-b)^2*(1+D) := by
    rw [← sq_abs (a-b)]
    linarith only [pow_le_pow_left₀ h₀ hD 2,
      mul_le_mul_of_nonneg_left hD (mul_nonneg h₀ (abs_nonneg (a-b)))]
  apply le_of_mul_le_mul_right _ (show 0 < 1+|a-b| by positivity)
  linarith only [mul_le_mul_of_nonneg_left he hn,
    mul_le_mul_of_nonneg_right ht (add_nonneg zero_le_one h₀)]

theorem divergence_pair {a b c d p : ℝ} (ha : a < 0) (hb : b < 0) (hc : c < 0) (hd : d < 0)
    (hp : 0 ≤ p) (hl : p ≤ exp a) (hr : p ≤ exp c) :
    p*|(c-d)-(a-b)|^2 ≤ (divergence a b+divergence c d)*(4+2*|(c-d)-(a-b)|) := by
  let D := |(c-d)-(a-b)|/2
  have hn : 0 ≤ D := by unfold D;positivity
  have he : p*D^2 ≤ (divergence a b+divergence c d)*(1+D) := by
    rcases le_total D |a-b| with h|h
    · exact (divergence_step ha hb hp hl h hn).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (divergence_nonneg hc hd)) (by positivity))
    have hu : D ≤ |c-d| := by
      unfold D at *
      linarith only [h,abs_sub (c-d) (a-b)]
    exact (divergence_step hc hd hp hr hu hn).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (divergence_nonneg ha hb)) (by positivity))
  unfold D at he
  linarith only [he]

end
end Foulkes.FixedScale.Spatial
