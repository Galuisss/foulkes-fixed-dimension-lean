import Foulkes.Transition.MixedLoadJacobian

namespace Foulkes.FixedScale.Transition

open Finset Real Set
open scoped BigOperators Classical
noncomputable section

theorem binaryCurvature_hasDerivAt {v : ℝ} (hv : v < 0) :
    HasDerivAt binaryCurvature (exp v*(1+exp v)/(1-exp v)^3) v := by
  have hn : 1-exp v ≠ 0 := (sub_pos.mpr (exp_lt_one_iff.mpr hv)).ne'
  have he := hasDerivAt_exp v
  have hD := (he.const_sub 1).pow 2
  have h := he.div hD (pow_ne_zero _ hn)
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat,show 2-1=1 by decide,pow_one,Pi.pow_apply]
  field_simp [hn]
  ring

/-- On a fixed negative half-line the real Euler curvature varies
with an explicit third-derivative bound. -/
theorem abs_binaryCurvature_sub_le {a b c : ℝ} (hc : c < 0) (ha : a ≤ c) (hb : b ≤ c) :
    |binaryCurvature a-binaryCurvature b| ≤ (2*exp c/(1-exp c)^3)*|a-b| := by
  have hd (u : ℝ) (hu : u ∈ Iic c) :
      ‖exp u*(1+exp u)/(1-exp u)^3‖ ≤ 2*exp c/(1-exp c)^3 := by
    have he := exp_le_exp.mpr hu
    have hc' := exp_lt_one_iff.mpr hc
    have hden := (sub_pos.mpr hc')
    rw [Real.norm_of_nonneg (div_nonneg (by positivity) (pow_nonneg (hden.le.trans
      (sub_le_sub_left he _)) _))]
    refine div_le_div₀ (by positivity) ?_ (pow_pos hden _) ?_
    · have h := mul_le_mul he (show 1+exp u ≤ 2 by linarith only [he,hc']) (by positivity) (by positivity)
      exact h.trans_eq (mul_comm _ _)
    · exact pow_le_pow_left₀ hden.le (sub_le_sub_left he _) _
  have h := (convex_Iic c).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (binaryCurvature_hasDerivAt (lt_of_le_of_lt (Set.mem_Iic.mp hu) hc)).hasDerivWithinAt)
    hd (Set.mem_Iic.mpr hb) (Set.mem_Iic.mpr ha)
  simpa only [Real.norm_eq_abs] using h

/-- The spatial Hessian entries of the positive-color pressure. -/
def positiveSpatialHessian {r : ℕ} (d : ℕ) (w : Fin (r+2) → ℝ) (ξ : ℝ)
    (j k : Fin (r+2)) : ℝ :=
  ∑ i : PositiveAlphabet r d, (i.val.2.val j:ℝ)*(i.val.2.val k:ℝ)*
    binaryCurvature (ξ+positiveSpatialLog i w)

/-- Spatial Hessian perturbations are controlled by weighted third
moments of the same finite color alphabet, with one radial factor
for each varied coordinate. -/
theorem abs_positiveSpatialHessian_sub_le {r d : ℕ} (v w : Fin (r+2) → ℝ)
    (ξ η : ℝ) (c : PositiveAlphabet r d → ℝ)
    (hc : ∀ i, c i < 0) (hv : ∀ i, ξ+positiveSpatialLog i v ≤ c i)
    (hw : ∀ i, η+positiveSpatialLog i w ≤ c i) (j k : Fin (r+2)) :
    |positiveSpatialHessian d v ξ j k-positiveSpatialHessian d w η j k| ≤
      ∑ i : PositiveAlphabet r d, (i.val.2.val j:ℝ)*(i.val.2.val k:ℝ)*
        (2*exp (c i)/(1-exp (c i))^3)*
        (|ξ-η|+∑ l, (i.val.2.val l:ℝ)*|v l-w l|) := by
  rw [positiveSpatialHessian,positiveSpatialHessian,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤
    (i.val.2.val j:ℝ)*(i.val.2.val k:ℝ)),mul_assoc ((i.val.2.val j:ℝ)*(i.val.2.val k:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := abs_binaryCurvature_sub_le (hc i) (hv i) (hw i)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (by positivity)
    (pow_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (hc i).le)) _)))
  rw [show ξ+positiveSpatialLog i v-(η+positiveSpatialLog i w) =
      (ξ-η)+positiveSpatialLog i (v-w) by simp [map_sub]; ring]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  rw [positiveSpatialLog_apply]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  simp only [Pi.sub_apply,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]

end
end Foulkes.FixedScale.Transition
