import Foulkes.Transition.Assembly.Pay

namespace Foulkes.FixedScale.Transition.Assembly
open Finset Filter Topology Real Spatial ActiveReal ActiveGapReal
noncomputable section
variable {r : ℕ} {q : CaseSequence r} {n : ℕ → ℕ} {s : ℕ → Sample r} {M : ℝ}

variable {C p : ℝ}

theorem PointBounds.alpha_le {x : Configuration r} {z : Sample r}
    (hb : PointBounds x z C p) (hC : 0 < C) :
    (-z.z.v 0)*x.aScale ≤ C := by
  have ht := mul_le_mul_of_nonneg_left hb.head (neg_nonneg.mpr (z.z.neg 0).le)
  linarith only [ht,mul_le_mul_of_nonneg_left (width_upper z.z.neg 0) hC.le]

theorem PointBounds.alpha_ge {x : Configuration r} {z : Sample r}
    (hb : PointBounds x z C p) : 1 ≤ (-z.z.v 0)*(C*x.aScale) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb.width (neg_nonneg.mpr (z.z.neg 0).le))
  rw [mul_comm]
  exact (one_le_inv_mul₀ (slack_pos z.z.neg 0)).mpr (slack_le _ _)

theorem PointBounds.short_separated {x : Configuration r} {z : Sample r}
    (hb : PointBounds x z C p) (hC : 0 < C) (hA : 0 < x.aScale)
    (hsep : 2*C^2*colorScale x ≤ x.aScale) (i : Fin (r+1)) :
    z.z.v i.succ ≤ 2*z.z.v 0 := by
  let v := z.z.v
  have ht : 2*(-v 0)*Spatial.width v i.succ ≤ 1 := by
    apply le_of_mul_le_mul_right _ hA
    have hu := mul_le_mul (hb.alpha_le hC) (hb.short i.succ (Fin.succ_ne_zero _))
      (z.z.width_pos _).le hC.le
    unfold v
    linarith only [hu,hsep]
  have hl : 1 ≤ Spatial.width v i.succ*(-v i.succ) :=
    (one_le_inv_mul₀ (slack_pos z.z.neg _)).mpr (slack_le _ _)
  apply le_of_mul_le_mul_right _ (z.z.width_pos i.succ)
  unfold v at *
  linarith only [ht,hl]

theorem PointBounds.small_exp {x : Configuration r} {z : Sample r}
    (hb : PointBounds x z C p) (hA : 0 < x.aScale)
    (hh : C ≤ x.hScale) : exp ((x.a:ℝ)*z.z.v 0) ≤ 1/2 := by
  have ht : 1 ≤ -z.z.v 0*(x.a:ℝ) := hb.alpha_ge.trans (mul_le_mul_of_nonneg_left
    ((le_div_iff₀ hA).mp hh) (neg_nonneg.mpr (z.z.neg 0).le))
  have he := add_one_le_exp (-(x.a:ℝ)*z.z.v 0)
  rw [neg_mul,exp_neg] at he
  exact (le_inv_comm₀ (exp_pos _) (by norm_num : (0:ℝ) < 2)).mpr
    (by linarith only [ht,he]) |>.trans_eq (one_div _).symm

theorem RangeData.color_over_A (h : RangeData q) :
    Tendsto (fun t => colorScale (q t)/(q t).aScale) atTop (𝓝 0) := by
  obtain ⟨D,hD,he⟩ := h.B_log
  have hl := (ShiftSparse.log_div_power_zero h.a_large (show (0:ℝ) < 1/2 by norm_num)).const_mul D
  rw [mul_zero] at hl
  refine squeeze_zero' (Eventually.of_forall fun t => div_nonneg
    (zero_le_one.trans (one_le_colorScale (h.normal t))) (h.a_scale_pos t).le) ?_ hl
  filter_upwards [he,h.A_lower] with t ht hw
  rw [← mul_div_assoc]
  exact div_le_div₀ (mul_nonneg hD.le (q t).log_a_pos.le) ht (rpow_pos_of_pos (q t).a_pos _) hw

theorem Target.axis_control (h : RangeData q) (y : Target q n s M) (hC : 0 < C)
    (hb : ∀ᶠ t in atTop, PointBounds (q t) (s t) C p) :
    ∀ᶠ t in atTop, (∀ i : Fin (r+1), (s t).z.v i.succ ≤ 2*(s t).z.v 0) ∧
      exp (((q t).a:ℝ)*(s t).z.v 0) ≤ 1/2 ∧ 2*(-(s t).z.v 0) ≤ 1-exp (s t).u := by
  have hl := h.color_over_A.const_mul (2*C^2)
  rw [mul_zero] at hl
  filter_upwards [hb,hl.eventually (ge_mem_nhds zero_lt_one),h.H_large.eventually_ge_atTop C,
    (y.head_pole h).eventually_ge_atTop 4,h.A_large.eventually_ge_atTop C] with t hb ht hh hp ha
  rw [← mul_div_assoc,div_le_one (h.a_scale_pos t)] at ht
  refine ⟨hb.short_separated hC (h.a_scale_pos t) ht,hb.small_exp (h.a_scale_pos t) hh,?_⟩
  have hv := width_upper (s t).z.neg 0
  have hh : 1 ≤ width (s t).z.v 0-1 := le_of_mul_le_mul_left (by rw [mul_one];exact ha.trans hb.head) hC
  have hw : 2 ≤ width (s t).z.v 0 := by linarith only [hh]
  apply le_of_mul_le_mul_left _ ((s t).z.width_pos 0)
  linarith only [hp,hv,mul_le_mul_of_nonneg_right hw (neg_nonneg.mpr ((s t).z.neg 0).le)]
end
end Foulkes.FixedScale.Transition.Assembly
