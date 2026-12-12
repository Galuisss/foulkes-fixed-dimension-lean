import Foulkes.FixedScale.LargeBox.Region

namespace Foulkes.FixedScale.LargeBox
open Finset Foulkes.Finite Real
noncomputable section

theorem exp_error {a b : ℂ} {L : ℝ} (ha : ‖Complex.exp a‖ ≤ L) (hb : ‖Complex.exp b‖ ≤ L) :
    ‖Complex.exp a-Complex.exp b‖ ≤ 2 * ‖a-b‖ * L := by
  have hL := (norm_nonneg _).trans hb
  rcases le_or_gt ‖a-b‖ 1 with h|h
  · rw [show Complex.exp a - Complex.exp b = (Complex.exp (a-b)-1)*Complex.exp b by
        rw [sub_mul,one_mul,← Complex.exp_add,sub_add_cancel],norm_mul]
    exact mul_le_mul (Complex.norm_exp_sub_one_le h) hb (norm_nonneg _) (by positivity)
  · refine (norm_sub_le _ _).trans ?_
    linarith only [ha,hb,mul_le_mul_of_nonneg_right h.le hL]

namespace Saddle
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A : ℝ}
    (ψ : ℝ) (φ : Fin (r+3) → ℝ)

theorem gaussian_decay (h : z.Regular A) (hφ : φ 0 = 0) :
    ‖Complex.exp (-(z.quadratic ψ φ:ℂ)/2)‖ ≤ exp (-damping r A*n*z.diagonal ψ φ) := by
  rw [Complex.norm_exp,Complex.div_ofNat_re,Complex.neg_re,Complex.ofReal_re,exp_le_exp]
  have hA := zero_lt_one.trans_le h.one
  have hp := phaseBound_pos (r:=r)
  have hq : 0 ≤ z.quadratic ψ φ :=
    sum_nonneg fun α _ => mul_nonneg ((exp_pos _).le.trans (z.curvature_lower α)) (sq_nonneg _)
  rw [damping,neg_mul,neg_mul,neg_div,neg_le_neg_iff,mul_assoc,inv_mul_le_iff₀ (by positivity)]
  linarith only [z.quadratic_lower ψ φ h hφ,
    mul_nonneg (mul_nonneg hA.le hp.le) hq]

theorem outer_decay (h : z.Regular A) (hφ : φ 0 = 0) (hs : ∀ i, |φ i| ≤ π) (hψ : |ψ| ≤ π)
    (ho : ¬z.central φ) :
    ‖Complex.exp (z.centeredLog ψ φ)‖ ≤ exp (-damping r A*n) := by
  simpa only [mul_one] using z.decay_estimate ψ φ h hφ hs hψ (w:=1)
    (by linarith only [z.outer_deficit ψ φ ho hs])

/-- Uniform absolute Gaussian approximation on the central arcs.
The error retains the same integrable quadratic decay. -/
theorem gaussian_error (h : z.Regular A) (hφ : φ 0 = 0) (hs : ∀ i, |φ i| ≤ π) (hψ : |ψ| ≤ π)
    (hc : z.central φ) :
    ‖Complex.exp (z.centeredLog ψ φ)-Complex.exp (-(z.quadratic ψ φ:ℂ)/2)‖ ≤
      2 * (thirdBound r A * n * z.diagonalCube ψ φ) *
        exp (-damping r A*n*z.diagonal ψ φ) := by
  have he := exp_error (z.decay_estimate ψ φ h hφ hs hψ (z.central_diagonal ψ φ hc))
    (z.gaussian_decay ψ φ h hφ)
  rw [neg_div,sub_neg_eq_add] at he
  rw [neg_div]
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (z.log_gaussian ψ φ h hφ) (by norm_num)) (exp_pos _).le)

end Saddle
end
end Foulkes.FixedScale.LargeBox
