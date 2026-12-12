import Foulkes.FixedScale.LargeBox.WeylLimit

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Real MeasureTheory Filter Topology
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A : ℝ}

def narrow : Prop := ∀ i j, i < j → z.variation i j ≤ 1

theorem phase_continuous : Continuous z.phaseError := by
  have h₁ (i : Fin (r+3)) : Continuous (fun v : Phases r => spatialPhase v i) :=
    (continuous_apply i).comp spatial_continuous
  have h₂ : Continuous chord := (continuous_const.mul Complex.continuous_ofReal).cexp
  apply Continuous.mul
  · apply continuous_finsetProd
    intro i _
    apply continuous_finsetProd
    intro j _
    exact ((continuous_const.mul (h₂.comp (h₁ i))).sub
      (continuous_const.mul (h₂.comp (h₁ j)))).div_const _
  · exact h₂.comp (continuous_finsetSum _ (fun i _ => (h₁ i).mul continuous_const))

theorem weyl_envelope (h : z.Regular A) (hv : z.narrow) (v : Phases r) :
    ‖z.phaseError (z.scale v)‖ ≤ (1+‖v‖)^((r+3)*(r+3)) := by
  have h₁ : 1 ≤ 1+‖v‖ := le_add_of_nonneg_right (norm_nonneg _)
  rw [phaseError,norm_mul,norm_chord,mul_one,norm_prod,pow_mul,show ((1+‖v‖)^(r+3))^(r+3) =
    ∏ _ : Fin (r+3), (1+‖v‖)^(r+3) by simp]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_prod]
  refine le_trans ?_ (pow_le_pow_right₀ h₁ (show (Ioi i).card ≤ r+3 by
    simpa only [card_univ,Fintype.card_fin] using (card_le_univ (Ioi i))))
  rw [← prod_const]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro j hj
  have hij := mem_Ioi.mp hj
  have hu := (z.pair_bound h v hij).trans (mul_le_of_le_one_right (norm_nonneg _) (hv i j hij))
  have hh := (norm_sub_norm_le (z.pair (z.scale v) i j) 1).trans hu
  rw [norm_one] at hh
  linarith

def pulse (v : Phases r) := z.kernel v * z.phaseError v

theorem pulse_measurable : AEStronglyMeasurable z.pulse volume :=
  z.kernel_measurable.mul z.phase_continuous.aestronglyMeasurable

def costBound (r : ℕ) (A : ℝ) := exp (((r+3:ℝ)*(r+3))^2 / (2*damping r A))

theorem pulse_bound (h : z.Regular A) (hv : z.narrow) (v : Phases r) :
    ‖z.pulse (z.scale v)‖ ≤ costBound r A * exp (-(damping r A/2 * ‖v‖^2)) := by
  have hp := damping_pos (r:=r) h.one
  have he : 1+‖v‖ ≤ exp ‖v‖ := by rw [add_comm]; exact add_one_le_exp _
  rw [pulse,norm_mul]
  refine (mul_le_mul (z.majorant h v)
    ((z.weyl_envelope h hv v).trans (pow_le_pow_left₀ (by positivity) he _))
    (norm_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,costBound,← exp_add,← exp_add,exp_le_exp]
  push_cast
  field_simp
  linarith only [sq_nonneg (damping r A*‖v‖-((r:ℝ)+3)*(r+3))]

end
end Foulkes.FixedScale.LargeBox.Saddle
