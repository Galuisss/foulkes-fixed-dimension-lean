import Foulkes.Transition.EmptyTaylor.Cauchy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Foulkes.FixedScale.Transition.EmptyTaylor

open Filter Topology Real
noncomputable section

/-- All higher coefficients and the truncated remainder use the same
bound, so a multiplier of size `M * Ω` retains its factor `Ω`. -/
theorem countTaylor_of_disk {f : ℂ → ℂ} {a ε P M : ℝ} {k : ℕ}
    (ha : 1 ≤ a) (hsep : 2 ≤ a^(2*ε)) (hk : P ≤ (2*ε)*(k+1))
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 (a^(1/2+4*ε))))
    (hM : ∀ w ∈ Metric.closedBall (0:ℂ) (a^(1/2+4*ε)), ‖f w‖ ≤ M) :
    (∀ j : ℕ, ‖((j.factorial:ℂ)⁻¹ * iteratedDeriv j f 0)‖ ≤ M/(a^(1/2+4*ε))^j) ∧
    ∀ u : ℂ, ‖u‖ ≤ a^(1/2+2*ε) → ‖f u-countTaylor f k u‖ ≤ 2*M*a^(-P) := by
  let R := a^(1/2+4*ε)
  have hR : 0 < R := rpow_pos_of_pos (zero_lt_one.trans_le ha) _
  have hb := fun u hu => hM u (Metric.sphere_subset_closedBall hu)
  have hM₀ : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 (Metric.mem_closedBall_self hR.le))
  exact ⟨norm_countCoeff_le hR hf hb,fun _ hu => norm_sub_countTaylor_power_le ha hM₀ hsep hk hf hb hu⟩

theorem eventually_countTaylor_order (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    {ε : ℝ} (hε : 0 < ε) (P : ℝ) :
    ∃ k : ℕ, ∀ᶠ n in atTop,
      1 ≤ a n ∧ 2 ≤ (a n)^(2*ε) ∧ P ≤ (2*ε)*(k+1) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (P/(2*ε))
  have hK := (div_le_iff₀ (mul_pos (by norm_num) hε)).mp hk
  refine ⟨k,?_⟩
  filter_upwards [ha.eventually_ge_atTop 1,( (tendsto_rpow_atTop (by positivity : 0 < 2*ε)).comp ha).eventually_ge_atTop 2]
    with n hn hn'
  exact ⟨hn,hn',by nlinarith only [hK,hε]⟩

end
end Foulkes.FixedScale.Transition.EmptyTaylor
