import Foulkes.Transition.ReferenceSaddleScale
import Foulkes.Transition.MixedSpatialLoad

namespace Foulkes.FixedScale.Transition

open Finset Real Spatial
open scoped BigOperators
noncomputable section

/-- All positive colors use a coordinate after the long axis, giving
a pole gap independent of the near-singular zero-color activity. -/
theorem positiveWeight_le_firstColor {r d : ℕ} (w : Fin (r+2) → ℝ)
    (hw : ∀ i, w i < 0) (hsort : Antitone w) {ξ : ℝ} (hξ : ξ ≤ 0)
    (α : PositiveAlphabet r d) :
    exp ξ*positiveWeight (fun k => exp (w k)) α ≤ exp (w (Fin.succ 0)) := by
  obtain ⟨i,hi⟩ := α.property
  rw [← exp_positiveSpatialLog,← exp_add]
  apply exp_le_exp.mpr
  rw [positiveSpatialLog_apply,← sum_erase_add _ _ (mem_univ i.succ)]
  have hrest : (∑ j ∈ univ.erase i.succ, (α.val.2.val j:ℝ)*w j) ≤ 0 :=
    sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hw j).le
  have hi' : (1:ℝ) ≤ α.val.2.val i.succ := by exact_mod_cast hi
  have hlocal := mul_le_mul_of_nonpos_right hi' (hw i.succ).le
  rw [one_mul] at hlocal
  linarith only [hrest,hlocal,hsort (Fin.succ_le_succ_iff.mpr (Fin.zero_le i)),hξ]

/-- The volume in the coordinates after the long axis is of the
order of the total count scale divided by the long-axis scale. -/
theorem reference_colorWidthProd_le {r : ℕ} (x : Configuration r)
    (w : Fin (r+2) → ℝ) (hw : ∀ j, w j < 0) {C : ℝ} (hm : 0 < x.m)
    (hvol : volume w ≤ C*x.scale) (hmload : x.m ≤ 2*(width w 0-1)*volume w) :
    (∏ i : Fin (r+1), width w i.succ) ≤ 2*C^2*x.scale^2/x.m := by
  let W := volume w
  let P := ∏ j : Fin (r+1), width w j.succ
  have hP0 : 0 ≤ P := prod_nonneg fun j _ => zero_le_one.trans (width_ge hw _)
  have hW : W = width w 0*P := by simp only [W,volume,P,Fin.prod_univ_succ]
  have hm' : x.m*P ≤ 2*W^2 := by
    have hL : 2*(width w 0-1)*W ≤ 2*width w 0*W :=
      mul_le_mul_of_nonneg_right (by linarith only [width_ge hw 0]) (zero_le_one.trans (volume_ge hw))
    have h := mul_le_mul_of_nonneg_right (hmload.trans hL) hP0
    change x.m*P ≤ 2*width w 0*W*P at h
    rw [show 2*width w 0*W*P=2*W*(width w 0*P) by ring,← hW] at h
    exact h.trans_eq (by ring)
  change P ≤ _
  rw [le_div_iff₀ hm,mul_comm P]
  exact hm'.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_le_one.trans (volume_ge hw)) hvol 2) (by norm_num)).trans_eq (by ring))

/-- The inverse positive-color pole gap is bounded by the volume
of the box in the coordinates following the long axis. -/
theorem reference_firstColorPole_inv_le {r : ℕ} (x : Configuration r)
    (w : Fin (r+2) → ℝ) (hw : ∀ j, w j < 0) {C : ℝ} (hm : 0 < x.m)
    (hvol : volume w ≤ C*x.scale) (hmload : x.m ≤ 2*(width w 0-1)*volume w) :
    (1-exp (w (Fin.succ 0)))⁻¹ ≤ 2*C^2*x.scale^2/x.m := by
  refine (show width w (Fin.succ 0) ≤ ∏ j : Fin (r+1), width w j.succ from ?_).trans
    (reference_colorWidthProd_le x w hw hm hvol hmload)
  rw [← mul_prod_erase _ _ (mem_univ (0:Fin (r+1)))]
  exact le_mul_of_one_le_right (zero_le_one.trans (width_ge hw _))
    (one_le_prod₀ fun j _ => width_ge hw j.succ)

/-- If the long logarithm is within half of every colored logarithm
of zero, the color-ratio product is bounded by the same box volume. -/
theorem colorRatioProduct_le_widthProd {r : ℕ} (w : Fin (r+2) → ℝ)
    (hw : ∀ j, w j < 0) (hsep : ∀ i : Fin (r+1), w i.succ/2 ≤ w 0) :
    (∏ i : Fin (r+1), (1-colorRatios (Fin.cons 0 w) i)⁻¹) ≤
      (2:ℝ)^(r+1)*∏ i : Fin (r+1), width w i.succ := by
  have hq (i : Fin (r+1)) : colorRatios (Fin.cons 0 w) i ≤ exp (w i.succ/2) := by
    unfold colorRatios
    simp only [Fin.cons_succ]
    exact exp_le_exp.mpr (by linarith only [hsep i])
  have hneg (i : Fin (r+1)) : exp (w i.succ/2) < 1 :=
    exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (hw _) (by norm_num))
  rw [← show (∏ _ : Fin (r+1), (2:ℝ)) = (2:ℝ)^(r+1) by simp,← prod_mul_distrib]
  apply prod_le_prod₀ (fun i _ => inv_nonneg.mpr (sub_nonneg.mpr ((hq i).trans (hneg i).le)))
  intro i _
  have hd := sub_le_sub_left (hq i) 1
  have hD : 0 < 1-colorRatios (Fin.cons 0 w) i := sub_pos.mpr ((hq i).trans_lt (hneg i))
  have hE : 0 < 1-exp (w i.succ) := sub_pos.mpr (exp_lt_one_iff.mpr (hw _))
  have hpow : exp (w i.succ/2)^2 = exp (w i.succ) := by rw [pow_two,← exp_add]; congr 1; ring
  have h := sq_nonneg (1-exp (w i.succ/2))
  simp only [width,← one_div,← mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ hD hE).mpr
  nlinarith only [h,hd,hpow]

/-- The first-log radius of the finite reference saddle is comparable
to the reciprocal of the long-axis scale. -/
theorem reference_axisLog_compare {r : ℕ} (x : Configuration r) (w : Fin (r+2) → ℝ)
    (hw : ∀ i, w i < 0) {B C : ℝ} (hB : 0 < B) (hC : 0 < C) (hA : 1 ≤ x.aScale)
    (hV : x.scale/2 ≤ volume w) (hV' : volume w ≤ B*x.scale)
    (h0 : x.m ≤ 2*(width w 0-1)*volume w)
    (h0' : (width w 0-1)*volume w ≤ C*x.m) :
    (1/(1+2*C))/x.aScale ≤ -w 0 ∧ -w 0 ≤ (2*B)/x.aScale := by
  have hR := x.scale_pos
  have hA' : 0 < x.aScale := zero_lt_one.trans_le hA
  have hs : x.aScale*x.scale = x.m := by
    unfold Configuration.aScale
    exact div_mul_cancel₀ _ hR.ne'
  have he : x.aScale ≤ (2*B)*(width w 0-1) := by
    apply (mul_le_mul_iff_of_pos_right hR).mp
    rw [hs]
    have h := mul_le_mul_of_nonneg_left hV' (by
      have := width_ge hw 0
      positivity : 0 ≤ 2*(width w 0-1))
    exact h0.trans (h.trans_eq (by ring))
  have he' : width w 0-1 ≤ (2*C)*x.aScale := by
    apply (mul_le_mul_iff_of_pos_right hR).mp
    rw [mul_assoc,hs]
    have h := mul_le_mul_of_nonneg_left hV (sub_nonneg.mpr (width_ge hw 0))
    nlinarith only [h,h0']
  have hW : width w 0 ≤ (1+2*C)*x.aScale := by nlinarith only [hA,he']
  have hn := neg_nonneg.mpr (hw 0).le
  constructor
  · rw [div_le_iff₀ hA',div_le_iff₀ (by positivity : 0 < 1+2*C)]
    exact (width_lower hw 0).trans ((mul_le_mul_of_nonneg_left hW hn).trans_eq (by ring))
  · rw [le_div_iff₀ hA']
    have h := mul_le_mul_of_nonneg_left he hn
    calc
      _ ≤ (-w 0)*(2*B)*(width w 0-1) := h.trans_eq (by ring)
      _ = (2*B)*((-w 0)*(width w 0-1)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (width_upper hw 0)

end
end Foulkes.FixedScale.Transition
