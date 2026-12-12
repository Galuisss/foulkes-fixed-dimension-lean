import Foulkes.Transition.Scales
import Foulkes.FixedScale.Spatial.PhaseLimit

namespace Foulkes.FixedScale.Transition.EmptyTaylor

open Filter Topology Real Spatial
noncomputable section

variable {r : ℕ}

theorem reference_phase_le (x : Configuration r) (ref : Sample r)
    {C : ℝ} (hC : 1 ≤ C) (hA : 0 < x.aScale)
    (hload : x.m ≤ ref.w 0)
    (hWidth₀ : x.aScale ≤ C*width ref.z.v 0)
    (hWidth₁ : width ref.z.v 0 ≤ C*x.aScale)
    (V : LargeBox.Phases r) :
    ‖(ref.phi false V 0:ℂ)*Complex.I‖ ≤ C^2*‖V‖/(x.aScale*√x.aScale) := by
  let A := x.aScale
  let W := width ref.z.v 0
  let m := ref.z.mass 0
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hW : 0 < W := ref.z.width_pos 0
  have hm : 0 < m := ref.z.mass_pos 0
  have hAsq : A^2 ≤ x.m := by
    unfold A Configuration.aScale
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos x.scale_pos),pow_two x.m]
    exact mul_le_mul_of_nonneg_left x.m_le_scale_sq (Nat.cast_nonneg _)
  have hMass : A ≤ C*m := by
    change A ≤ C*(ref.w 0/W)
    rw [← mul_div_assoc,le_div_iff₀ hW]
    exact ((mul_le_mul_of_nonneg_left hWidth₁ hA.le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (hAsq.trans hload) hC'.le)
  have hRoot : √A ≤ C*√m := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (mul_nonneg hC'.le (sqrt_nonneg _))).mp
    rw [sq_sqrt hA.le,mul_pow,sq_sqrt hm.le]
    exact hMass.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hC,sq_nonneg (C-1)] : C ≤ C^2) hm.le)
  have hP := mul_le_mul hWidth₀ hRoot (sqrt_nonneg _) (mul_nonneg hC'.le hW.le)
  have he : W*ref.phi false V 0 = V ((0:Fin (r+2)).succ)/√m := ref.z.angle_eval false V 0
  have hh := congrArg abs he
  rw [abs_mul,abs_div,abs_of_pos hW,abs_of_pos (sqrt_pos.mpr hm)] at hh
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    le_div_iff₀ (mul_pos hA (sqrt_pos.mpr hA))]
  have h := mul_le_mul_of_nonneg_right hP (abs_nonneg (ref.phi false V 0))
  have hv := norm_le_pi_norm V ((0:Fin (r+2)).succ)
  rw [Real.norm_eq_abs] at hv
  have hh' := (eq_div_iff (sqrt_pos.mpr hm).ne').mp hh
  have he := mul_le_mul_of_nonneg_left hv (sq_nonneg C)
  nlinarith only [h,hh',he]

theorem eventually_degree_power (q : CaseSequence r)
    (ha : Tendsto (fun n => (q n).a) atTop atTop) (hn : ∀ n, (q n).Normal)
    (hR : UpperBound (fun n => (q n).scale) (fun n => (q n).a))
    (hH : UpperBound (fun n => (q n).hScale) (fun n => log (q n).a))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ((q n).b:ℝ)+2 ≤ ((q n).a:ℝ)^(1+δ) := by
  obtain ⟨J,hJ,hR⟩ := hR
  obtain ⟨G,hG,hH⟩ := hH
  let K := 2+((r:ℝ)+1)*J^2*G
  have hK : 0 < K := by dsimp [K]; positivity
  have ha' : Tendsto (fun n => ((q n).a:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ha
  have hlo := ((isLittleO_log_rpow_atTop hδ).comp_tendsto ha').bound (one_div_pos.mpr hK)
  filter_upwards [hR,hH,hlo,(tendsto_log_atTop.comp ha').eventually_ge_atTop 1] with n hR hH hlo hLog
  let x := q n
  have hB := (colorScale_le_of_scale_le (hn n) hR).trans (mul_le_mul_of_nonneg_left hH hJ.le)
  have hk := (k_le_scale_mul_colorScale (hn n)).trans
    (mul_le_mul hR hB (zero_le_one.trans (one_le_colorScale (hn n))) (mul_nonneg hJ.le x.a_pos.le))
  have hx : (2:ℝ) ≤ x.a := by exact_mod_cast x.a_ge_two
  have hh := mul_le_mul_of_nonneg_left hk (show (0:ℝ) ≤ r+1 by positivity)
  have hba : ((x.b:ℝ)+2) ≤ (x.a:ℝ)*(K*log x.a) := by
    change 1 ≤ log (x.a:ℝ) at hLog
    have he := mul_le_mul_of_nonneg_left hLog (show 0 ≤ 2*(x.a:ℝ) by positivity)
    unfold K
    nlinarith only [x.b_le (hn n),hh,hx,he]
  have hp : K*log x.a ≤ (x.a:ℝ)^δ := by
    change ‖log (x.a:ℝ)‖ ≤ (1/K)*‖(x.a:ℝ)^δ‖ at hlo
    rw [norm_of_nonneg x.log_a_pos.le,norm_of_nonneg (rpow_nonneg x.a_pos.le _),
      one_div,inv_mul_eq_div,le_div_iff₀ hK,mul_comm] at hlo
    exact hlo
  refine hba.trans ((mul_le_mul_of_nonneg_left hp x.a_pos.le).trans_eq ?_)
  rw [rpow_add x.a_pos,rpow_one]

end
end Foulkes.FixedScale.Transition.EmptyTaylor
