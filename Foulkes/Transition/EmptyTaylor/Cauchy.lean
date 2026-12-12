import Foulkes.Transition.CurveCentralTaylor
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Foulkes.FixedScale.Transition.EmptyTaylor

open Finset Real MeasureTheory
open scoped Topology
noncomputable section

/-- The coefficients used by `countTaylor` satisfy the Cauchy bound. -/
theorem norm_countCoeff_le {f : ℂ → ℂ} {R M : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R))
    (hM : ∀ w ∈ Metric.sphere (0:ℂ) R, ‖f w‖ ≤ M) (k : ℕ) :
    ‖((k.factorial:ℂ)⁻¹ * iteratedDeriv k f 0)‖ ≤ M/R^k := by
  let g (w : ℂ) := (1/w^(k+1))*f w
  have hC := hf.circleIntegral_one_div_sub_center_pow_smul hR k
  simp only [sub_zero,smul_eq_mul] at hC
  change (∮ w in C(0,R), g w) = (2*(π:ℂ)*Complex.I/(k.factorial:ℂ))*iteratedDeriv k f 0 at hC
  have hne : (2*(π:ℂ)*Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero
  have he : ((k.factorial:ℂ)⁻¹ * iteratedDeriv k f 0) =
      (2*(π:ℂ)*Complex.I)⁻¹ • ∮ w in C(0,R), g w := by
    rw [hC,smul_eq_mul,div_eq_mul_inv,← mul_assoc,← mul_assoc,inv_mul_cancel₀ hne,one_mul]
  rw [he]
  have hbound (w : ℂ) (hw : w ∈ Metric.sphere (0:ℂ) R) : ‖g w‖ ≤ M/R^(k+1) := by
    have hnorm : ‖w‖ = R := by simpa using hw
    simp only [g,norm_mul,norm_div,norm_one,norm_pow,hnorm]
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (hM w hw) (pow_nonneg hR.le _)
  refine (circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hbound).trans_eq ?_
  rw [pow_succ]
  field_simp

theorem countTaylor_zero (f : ℂ → ℂ) (u : ℂ) : countTaylor f 0 u = f 0 := by
  simp [countTaylor]

theorem countTaylor_one (f : ℂ → ℂ) (u : ℂ) :
    countTaylor f 1 u = f 0+deriv f 0*u := by
  simp [countTaylor, sum_range_succ]

theorem norm_sub_countTaylor_le {f : ℂ → ℂ} {R M : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R))
    (hM : ∀ w ∈ Metric.sphere (0:ℂ) R, ‖f w‖ ≤ M)
    {u : ℂ} (hu : ‖u‖ ≤ R/2) (k : ℕ) :
    ‖f u-countTaylor f k u‖ ≤ 2*M*(‖u‖/R)^(k+1) :=
  Foulkes.PaperLib.norm_sub_taylor_sum_le_of_differentiableOn_closedBall hR hf hM hu k

/-- A fixed truncation gives any prescribed power saving when the
evaluation disk is smaller than the Cauchy disk by a power of the base. -/
theorem norm_sub_countTaylor_power_le {f : ℂ → ℂ} {a ε P M : ℝ} {k : ℕ}
    (ha : 1 ≤ a) (hM₀ : 0 ≤ M)
    (hsep : 2 ≤ a^(2*ε)) (hk : P ≤ (2*ε)*(k+1))
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 (a^(1/2+4*ε))))
    (hM : ∀ w ∈ Metric.sphere (0:ℂ) (a^(1/2+4*ε)), ‖f w‖ ≤ M)
    {u : ℂ} (hu : ‖u‖ ≤ a^(1/2+2*ε)) :
    ‖f u-countTaylor f k u‖ ≤ 2*M*a^(-P) := by
  have ha' : 0 < a := zero_lt_one.trans_le ha
  let R := a^(1/2+4*ε)
  have hR : 0 < R := rpow_pos_of_pos ha' _
  have hq : a^(1/2+2*ε)/R = a^(-(2*ε)) := by
    dsimp [R]
    rw [← rpow_sub ha']
    congr 1
    ring
  have hup : ‖u‖/R ≤ a^(-(2*ε)) :=
    (div_le_div_of_nonneg_right hu hR.le).trans_eq hq
  have hhalf : ‖u‖ ≤ R/2 := by
    have hh := (div_le_iff₀ hR).mp (hup.trans (show a^(-(2*ε)) ≤ 1/2 by
      rw [rpow_neg ha'.le,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hsep))
    linarith only [hh]
  have hpow := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hR.le) hup (k+1)
  rw [← rpow_mul_natCast ha'.le] at hpow
  have hexp : -(2*ε)*((k+1:ℕ):ℝ) ≤ -P := by push_cast; linarith only [hk]
  exact (norm_sub_countTaylor_le hR hf hM hhalf k).trans
    (mul_le_mul_of_nonneg_left (hpow.trans (rpow_le_rpow_of_exponent_le ha hexp))
      (mul_nonneg (by norm_num) hM₀))

end
end Foulkes.FixedScale.Transition.EmptyTaylor
