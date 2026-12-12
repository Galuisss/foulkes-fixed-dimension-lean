import Foulkes.Transition.LargeInsertion
import Foulkes.Transition.InsertionScale
import Foulkes.FixedScale.Spatial.Deform

namespace Foulkes.FixedScale.Transition.EmptySign

open Finset Real Spatial
noncomputable section

variable {r a b : ℕ}

def insertion (a b : ℕ) (w : Fin (r+2) → ℝ) (s ξ : ℝ) : ℝ :=
  axisLogReal (w 0) a b s-axisLogReal (w 0) b a s -
    (positiveCountPressure b (fun i => exp (w i)) ξ-positiveCountPressure a (fun i => exp (w i)) ξ)

/-- The finite geometric width gap at the real count center. -/
def scale (v : ℝ) (a b : ℕ) (s : ℝ) : ℝ :=
  exp (v*((a:ℝ)-s+1))*(1-exp v^(b-a))/(1-exp v)

def omega (q : Configuration r) (v s : ℝ) : ℝ :=
  q.aScale*exp (v*((q.a:ℝ)-s))*(1-exp v^(q.b-q.a))

def colorProduct (w : Fin (r+2) → ℝ) : ℝ :=
  ∏ i : Fin (r+1), (1-colorRatios (Fin.cons 0 w) i)⁻¹

theorem scale_nonneg {v : ℝ} (hv : v < 0) (a b : ℕ) (s : ℝ) : 0 ≤ scale v a b s :=
  div_nonneg (mul_nonneg (exp_pos _).le
    (sub_nonneg.mpr (pow_le_one₀ (exp_pos _).le (exp_lt_one_iff.mpr hv).le)))
    (sub_pos.mpr (exp_lt_one_iff.mpr hv)).le

theorem scale_pos {v : ℝ} (hv : v < 0) (hab : a < b) (s : ℝ) : 0 < scale v a b s := by
  have hx := exp_lt_one_iff.mpr hv
  exact div_pos (mul_pos (exp_pos _) (sub_pos.mpr
    (pow_lt_one₀ (exp_pos _).le hx (by omega)))) (sub_pos.mpr hx)

theorem scale_power_lower {v s C : ℝ} (ha : 0 < a) (hab : a < b)
    (hv : v < 0) (hs : 0 ≤ s) (hC : (-v)*((a:ℝ)+1) ≤ C*log a) :
    (a:ℝ)^(-C) ≤ scale v a b s :=
  insertionScale_rpow_le ha hab hv hs hC

theorem insertion_ge_margin {w : Fin (r+2) → ℝ} (hab : a ≤ b)
    (hw : w 0 < 0) (hq : ∀ i : Fin (r+1), w i.succ < w 0)
    {ξ s c : ℝ} (hξ : ξ ≤ 0) (hs0 : 0 ≤ s) (hs : s < (a:ℝ)+1)
    (hc : c ≤ 1-exp (w 0*s)*(1+exp ξ*(colorProduct w-1)/(1-exp ξ*exp (w 0)^(a+1)))) :
    c*scale (w 0) a b s ≤ insertion a b w s ξ := by
  have hf := actual_countInsertion_bound hab (Fin.cons 0 w) rfl hw hq hξ hs0 hs
  simp only [Fin.cons_succ] at hf
  refine (mul_le_mul_of_nonneg_right hc (scale_nonneg hw a b s)).trans ?_
  refine (le_of_eq ?_).trans hf
  unfold scale colorProduct
  ring

theorem insertion_le_two_scale {w : Fin (r+2) → ℝ} (hab : a ≤ b)
    (hw : w 0 < 0) (hq : ∀ i : Fin (r+1), w i.succ < w 0)
    {ξ s : ℝ} (hξ : ξ ≤ 0) (hs0 : 0 ≤ s) (hs : s < (a:ℝ)+1)
    (htail : exp (w 0*((a:ℝ)-s+1)) ≤ 1/2) :
    insertion a b w s ξ ≤ 2*scale (w 0) a b s := by
  have hx := exp_lt_one_iff.mpr hw
  have hcol : 0 ≤ positiveCountPressure b (fun i => exp (w i)) ξ -
      positiveCountPressure a (fun i => exp (w i)) ξ := by
    have h := positiveCountPressure_increment hab (Fin.cons 0 w) rfl ξ
    simp only [Fin.cons_succ] at h
    rw [h]
    exact sum_nonneg fun n hn =>
      (positiveColorShell_bound (exp_pos _) hx (exp_pos ξ).le (exp_le_one_iff.mpr hξ)
        (colorRatios (Fin.cons 0 w)) (fun _ => (exp_pos _).le)
        (fun i => exp_lt_one_iff.mpr (sub_neg.mpr (hq i))) (Nat.succ_pos a) (mem_Ico.mp hn).1).1
  have hAxis := (axisLogReal_swap_bounds hw hab hs0 hs).2
  have he : axisGapEnvelopeReal (w 0) a b s =
      scale (w 0) a b s*(1-exp (w 0*s)) := by unfold axisGapEnvelopeReal scale; ring
  unfold insertion
  refine (sub_le_self _ hcol).trans (hAxis.trans ?_)
  rw [he,← mul_div_assoc',mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (scale_nonneg hw a b s)
  rw [div_le_iff₀ (by linarith only [htail] : 0 < 1-exp (w 0*((a:ℝ)-s+1)))]
  linarith only [htail,exp_pos (w 0*s)]

theorem insertion_ge_half_of_large_colors {w : Fin (r+2) → ℝ} (hab : a ≤ b)
    (hw : w 0 < 0) (hq : ∀ i : Fin (r+1), w i.succ < w 0)
    {ξ s c C B : ℝ} (hξ : ξ ≤ 0) (hs0 : 0 ≤ s) (hs : s < (a:ℝ)+1)
    (hc : 0 < c) (hC : 0 ≤ C) (hB : 1 ≤ B) (hlarge : 4*(1+2*C) ≤ c^2*B)
    (hsB : c*B ≤ -(w 0*s)) (hQ : colorProduct w ≤ C*B)
    (hsmall : exp ξ*exp (w 0)^(a+1) ≤ 1/2) :
    (1/2)*scale (w 0) a b s ≤ insertion a b w s ξ := by
  have h := actual_largeColor_countInsertion_ge_half hab (Fin.cons 0 w) rfl hw hq
    hξ hs0 hs hc hC hB hlarge hsB hQ hsmall
  simp only [Fin.cons_succ] at h
  change scale (w 0) a b s/2 ≤ insertion a b w s ξ at h
  exact (le_of_eq (by ring : 1/2*scale (w 0) a b s = scale (w 0) a b s/2)).trans h

theorem scale_eq_exp_width (q : Configuration r) (v s : ℝ) :
    scale v q.a q.b s =
      exp v*(1-exp v)⁻¹*(exp (v*((q.a:ℝ)-s))*(1-exp v^(q.b-q.a))) := by
  unfold scale
  rw [mul_add, mul_one, exp_add]
  ring

theorem scale_compare_omega (q : Configuration r) {v s A : ℝ} {C : ℝ} (hv : v < 0)
    (hC : 0 < C) (hL : A ≤ C*(1-exp v)⁻¹) (hU : (1-exp v)⁻¹ ≤ C*A)
    (hA : A = q.aScale) (he : 1/2 ≤ exp v) :
    (1/(2*C))*omega q v s ≤ scale v q.a q.b s ∧
      scale v q.a q.b s ≤ C*omega q v s := by
  let X := exp (v*((q.a:ℝ)-s))*(1-exp v^(q.b-q.a))
  let W := (1-exp v)⁻¹
  have hW : 0 ≤ W := inv_nonneg.mpr (sub_pos.mpr (exp_lt_one_iff.mpr hv)).le
  have hX : 0 ≤ X := mul_nonneg (exp_pos _).le (sub_nonneg.mpr
    (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr hv.le)))
  rw [scale_eq_exp_width]
  have hOmega : omega q v s = A*X := by unfold omega X; rw [hA]; ring
  rw [hOmega,← mul_assoc]
  change (1/(2*C))*A*X ≤ exp v*W*X ∧ exp v*W*X ≤ C*(A*X)
  rw [← mul_assoc C]
  constructor
  · apply mul_le_mul_of_nonneg_right _ hX
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (mul_pos (by norm_num) hC)]
    have h := mul_le_mul_of_nonneg_right he (mul_nonneg hW hC.le)
    nlinarith only [h,hL]
  · exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left hW (exp_le_one_iff.mpr hv.le)).trans hU) hX

end
end Foulkes.FixedScale.Transition.EmptySign
