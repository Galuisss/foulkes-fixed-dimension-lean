import Foulkes.Transition.EmptySign.Medium
import Foulkes.Transition.ActiveReal.Geometry
import Foulkes.Transition.ActiveGapReal.Shell

namespace Foulkes.FixedScale.Transition.EmptySign

open Finset Real Filter Topology Spatial
noncomputable section

variable {r : ℕ}

/-- Real saddle bounds used by the insertion sign. -/
structure Geometry (q : Configuration r) (w : Fin (r+2) → ℝ) (C : ℝ) : Prop where
  head_lower : q.aScale ≤ C*width w 0
  head_upper : width w 0 ≤ C*q.aScale
  tail_upper : ∀ i : Fin (r+1), width w i.succ ≤ C*colorScale q
  volume_upper : volume w ≤ C*q.scale
  first_lower : 1/C ≤ exp (w 1)

private theorem exp_sub_le_dist {x y : ℝ} (hx : x ≤ y) (hy : y ≤ 0) :
    exp y-exp x ≤ y-x := by
  have h : exp x = exp y*exp (x-y) := by rw [← exp_add]; congr 1; ring
  rw [h,← mul_one_sub]
  have hh : 0 ≤ 1-exp (x-y) := sub_nonneg.mpr (exp_le_one_iff.mpr (sub_nonpos.mpr hx))
  exact (mul_le_of_le_one_left hh (exp_le_one_iff.mpr hy)).trans (by linarith [add_one_le_exp (x-y)])

private theorem abs_exp_sub_le_dist {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |exp x-exp y| ≤ |x-y| := by
  rcases le_total x y with h|h
  · rw [abs_sub_comm (exp x),abs_sub_comm x,
      abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact exp_sub_le_dist h hy
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact exp_sub_le_dist h hx

theorem width_comparable_of_close {w v : Fin (r+2) → ℝ}
    (hw : ∀ i, w i < 0) (hv : ∀ i, v i < 0) (i : Fin (r+2))
    (hc : |w i-v i| * width v i ≤ 1/2) :
    width v i ≤ 2*width w i ∧ width w i ≤ 2*width v i := by
  have h₀ := slack_pos hv i
  have h₁ := slack_pos hw i
  change |w i-v i| *(slack v i)⁻¹ ≤ 1/2 at hc
  rw [← div_eq_mul_inv,div_le_iff₀ h₀] at hc
  have hD := (abs_exp_sub_le_dist (hw i).le (hv i).le).trans hc
  rw [abs_le] at hD
  change (slack v i)⁻¹ ≤ 2*(slack w i)⁻¹ ∧ (slack w i)⁻¹ ≤ 2*(slack v i)⁻¹
  simp only [← one_div,mul_one_div,div_le_div_iff₀ h₀ h₁,div_le_div_iff₀ h₁ h₀,one_mul]
  unfold slack at *
  constructor <;> linarith only [hD.1,hD.2,h₀]

/-- A saddle that is close to the zero-count-tilt reference in its
coordinate widths inherits the uniform real geometry. -/
theorem eventually_geometry_of_reference (q : CaseSequence r) (ref : ∀ t, ActiveReal.Reference (q t))
    (w : ℕ → Fin (r+2) → ℝ) (hn : ∀ t, (q t).Normal)
    (hk : UpperBound (fun t => (q t).scale) (fun t => (q t).k))
    (hhead : ∀ᶠ t in atTop, 2^(r+3) < ActiveReal.loads (q t) 0)
    (hneg : ∀ᶠ t in atTop, ∀ i, w t i < 0)
    (hclose : ∀ᶠ t in atTop, ∀ i, |w t i-(ref t).v i| *width (ref t).v i ≤ 1/4) :
    ∃ C > (0:ℝ), ∀ᶠ t in atTop, Geometry (q t) (w t) C := by
  obtain ⟨K,hK,hk⟩ := hk
  obtain ⟨D,hD,hG⟩ := ActiveReal.saddle_geometry r 0 hK
  let C := ((2:ℝ)^(r+2)+exp 1+2)*D
  have hC : 0 < C := by unfold C; positivity
  have hC2 : 2*D ≤ C := by unfold C; nlinarith only [hD,exp_pos 1,pow_pos (by norm_num : (0:ℝ)<2) (r+2)]
  have hCe : exp 1*D ≤ C := by unfold C; nlinarith only [hD,pow_pos (by norm_num : (0:ℝ)<2) (r+2)]
  have hCV : (2:ℝ)^(r+2)*D ≤ C := by unfold C; nlinarith only [hD,exp_pos 1]
  refine ⟨C,hC,?_⟩
  filter_upwards [hk,hhead,hneg,hclose] with t hkt hht hnt hct
  let v := (ref t).v
  have hg := hG (q t) (ref t) (hn t) hkt hht (by norm_num : -(0:ℝ) ≤ 0)
  have hwi := fun i => width_comparable_of_close hnt (ref t).neg i ((hct i).trans (by norm_num))
  have hA : 0 < (q t).aScale := div_pos ((q t).normal_m_pos (hn t)) (q t).scale_pos
  have hB : 0 < colorScale (q t) := div_pos (q t).scale_pos hA
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine hg.2.2.1.trans ((mul_le_mul_of_nonneg_left
      ((sub_le_self _ zero_le_one).trans (hwi 0).1) hD.le).trans ?_)
    rw [← mul_assoc,mul_comm D]
    exact mul_le_mul_of_nonneg_right hC2 (zero_le_one.trans (width_ge hnt 0))
  · exact ((hwi 0).2.trans (mul_le_mul_of_nonneg_left hg.2.2.2.1 (by norm_num))).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC2 hA.le)
  · intro i
    exact ((hwi i.succ).2.trans (mul_le_mul_of_nonneg_left
      (hg.2.2.2.2.1 _ (Fin.succ_ne_zero _)) (by norm_num))).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC2 hB.le)
  · have hV : volume (w t) ≤ (2:ℝ)^(r+2)*volume v := by
      have h := prod_le_prod₀ (s:=univ) (fun i _ => zero_le_one.trans (width_ge hnt i))
        (fun i _ => (hwi i).2)
      simpa only [volume,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using h
    exact (hV.trans (mul_le_mul_of_nonneg_left hg.2.1 (by positivity))).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCV (q t).scale_pos.le)
  · have hi := (le_mul_of_one_le_right (abs_nonneg (w t 1-v 1))
      (width_ge (ref t).neg 1)).trans (hct 1)
    have he : exp (v 1) ≤ exp 1*exp (w t 1) := by
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith only [(abs_le.mp hi).1])
    apply (div_le_iff₀ hC).mpr
    have hh := hg.2.2.2.2.2.trans he
    rw [div_le_iff₀ hD] at hh
    exact (hh.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hCe (exp_pos _).le)

theorem head_rate_bounds {q : Configuration r} {w : Fin (r+2) → ℝ} {C : ℝ}
    (hC : 0 < C) (hA : 2*C ≤ q.aScale) (hw : ∀ i, w i < 0)
    (hg : Geometry q w C) :
    1/(C*q.aScale) ≤ -w 0 ∧ -w 0 ≤ (2*C)/q.aScale := by
  have hτ := neg_pos.mpr (hw 0)
  have hA₀ := (mul_pos (by norm_num : (0:ℝ)<2) hC).trans_le hA
  constructor
  · rw [div_le_iff₀ (mul_pos hC hA₀)]
    exact (width_lower hw 0).trans (mul_le_mul_of_nonneg_left hg.head_upper hτ.le)
  · rw [le_div_iff₀ hA₀]
    have h := mul_le_mul_of_nonneg_left hg.head_lower hτ.le
    have h' := width_upper hw 0
    have hA' := mul_le_mul_of_nonneg_left hA hτ.le
    nlinarith only [h,h',hA',mul_le_mul_of_nonneg_left h' hC.le]

theorem colorProduct_le_scale {q : Configuration r} {w : Fin (r+2) → ℝ} {C : ℝ}
    (hC : 0 < C) (hA : 0 < q.aScale) (hw : ∀ i, w i < 0)
    (hg : Geometry q w C) (hsep : ∀ i : Fin (r+1), w i.succ ≤ 2*w 0) :
    colorProduct w ≤ (2:ℝ)^(r+1)*C^2*colorScale q := by
  have hi := ActiveGapReal.colorFactor_le_volume (hw 0) hsep
  have hEq : colorProduct w = ActiveGapReal.colorFactor w := by
    simp only [colorProduct,ActiveGapReal.colorFactor,colorRatios,Fin.cons_succ]
  rw [hEq]
  refine hi.trans ?_
  have hL : q.aScale/C ≤ width w 0 := (div_le_iff₀ hC).mpr
    (hg.head_lower.trans_eq (mul_comm _ _))
  have hfield := div_le_div₀ (mul_nonneg hC.le q.scale_pos.le) hg.volume_upper (div_pos hA hC) hL
  refine (mul_le_mul_of_nonneg_left hfield (by positivity : 0 ≤ (2:ℝ)^(r+1))).trans_eq ?_
  unfold colorScale
  field_simp [hC.ne',hA.ne']

end
end Foulkes.FixedScale.Transition.EmptySign
