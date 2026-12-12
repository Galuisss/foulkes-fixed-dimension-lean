import Foulkes.Transition.CurveMomentBound

namespace Foulkes.FixedScale.Transition

open Finset Real
open scoped BigOperators
noncomputable section

/-- Every logarithmic count derivative of the positive-color insertion
retains the same width-gap factor, with an explicit disk-radius cost. -/
theorem complexColorInsertion_countDerivative_le {r a b : ℕ} (hab : a ≤ b)
    (y : Fin (r+2) → ℂ) (z : ℂ) {R : ℝ} (hR : 0 < R)
    (hy : 0 < ‖y 0‖) (hy' : ‖y 0‖ < 1)
    (hrat : ∀ k : Fin (r+1), ‖y k.succ‖/‖y 0‖ < 1)
    (h₀ : ∀ i : PositiveAlphabet r a, ‖z*positiveWeight y i‖*exp R < 1)
    (h₁ : ∀ i : PositiveAlphabet r b, ‖z*positiveWeight y i‖*exp R < 1)
    (hsmall : (‖z‖*exp R)*‖y 0‖^(a+1) ≤ 1/2) (k : ℕ) :
    ‖iteratedDeriv k (fun w => complexPositiveCountPressure b y (z*Complex.exp w) -
      complexPositiveCountPressure a y (z*Complex.exp w)) 0‖ ≤
      k.factorial * ((3/2)*(‖z‖*exp R)*‖y 0‖^(a+1)*(1-‖y 0‖^(b-a))/(1-‖y 0‖) *
        ((∏ i : Fin (r+1), (1-‖y i.succ‖/‖y 0‖)⁻¹)-1)) / R^k := by
  have hdprime {d : ℕ} {w : ℂ} (hw : ‖w‖ ≤ R)
      (h : ∀ i : PositiveAlphabet r d, ‖z*positiveWeight y i‖*exp R < 1)
      (i : PositiveAlphabet r d) : ‖(z*Complex.exp w)*positiveWeight y i‖ < 1 := by
    rw [mul_right_comm z,norm_mul]
    exact (mul_le_mul_of_nonneg_left
      ((Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr hw)) (norm_nonneg _)).trans_lt (h i)
  have hd {d : ℕ} (h : ∀ i : PositiveAlphabet r d, ‖z*positiveWeight y i‖*exp R < 1) :
      DifferentiableOn ℂ (fun w => complexPositiveCountPressure d y (z*Complex.exp w)) (Metric.closedBall 0 R) := by
    intro w hw
    exact (complexPositiveCountPressure_hasDerivAt_logShift y z w
      (hdprime (by simpa using hw) h)).differentiableAt.differentiableWithinAt
  refine norm_iteratedDeriv_le_of_disk_bound hR ((hd h₁).sub (hd h₀)) (fun w hw => ?_) k
  have hw' : ‖w‖ ≤ R := by exact (by simpa using hw : ‖w‖ = R).le
  have hz : ‖z*Complex.exp w‖ ≤ ‖z‖*exp R := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr hw')) (norm_nonneg _)
  have hsmall' := (mul_le_mul_of_nonneg_right hz (pow_nonneg (norm_nonneg _) _)).trans hsmall
  have h := complexPositiveCountPressure_increment_norm_le hab y (z*Complex.exp w) hy hy' hrat hsmall'
  have hprod : 0 ≤ (∏ i : Fin (r+1), (1-‖y i.succ‖/‖y 0‖)⁻¹)-1 := by
    apply sub_nonneg.mpr
    apply one_le_prod₀
    intro i _
    exact (one_le_inv₀ (sub_pos.mpr (hrat i))).2 (sub_le_self _ (div_nonneg (norm_nonneg _) hy.le))
  refine h.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hy'.le)) hprod)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hz (by norm_num)) (pow_nonneg (norm_nonneg _) _))
      (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hy'.le))

end
end Foulkes.FixedScale.Transition
