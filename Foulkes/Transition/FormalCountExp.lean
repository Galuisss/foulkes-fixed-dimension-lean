import Foulkes.Transition.BinomialDerivative

namespace Foulkes.FixedScale.CountCurve

open PowerSeries
open scoped BigOperators
noncomputable section

private theorem ringChoose_rec (t : ℝ) (n : ℕ) :
    Ring.choose t (n+1)*(n+1) = (t-n)*Ring.choose t n := by
  rw [ringChoose_eq_product,ringChoose_eq_product,Finset.prod_range_succ,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_succ]
  have h₀ : (n.factorial:ℝ) ≠ 0 := by positivity
  have h₁ : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp [h₀,h₁]

private theorem derivative_binomialSeries (t : ℝ) :
    PowerSeries.derivative (PowerSeries.binomialSeries ℝ t)*(1+PowerSeries.X) =
      PowerSeries.C t*PowerSeries.binomialSeries ℝ t := by
  apply PowerSeries.ext
  intro n
  have hp := ringChoose_rec t n
  rw [mul_add,mul_one,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_derivative]
  cases n with
  | zero =>
      simp [binomialSeries_coeff]
  | succ n =>
      rw [PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_derivative]
      simp only [binomialSeries_coeff,smul_eq_mul,mul_one,Nat.cast_succ] at *
      linarith only [hp]

private theorem normalized_solution_unique (t : ℝ) (P Q : PowerSeries ℝ)
    (hP : PowerSeries.derivative P*(1+PowerSeries.X)=PowerSeries.C t*P)
    (hQ : PowerSeries.derivative Q*(1+PowerSeries.X)=PowerSeries.C t*Q)
    (h0 : P.constantCoeff=Q.constantCoeff) : P = Q := by
  have h (R : PowerSeries ℝ) (hR : PowerSeries.derivative R*(1+PowerSeries.X)=PowerSeries.C t*R)
      (k : ℕ) : PowerSeries.coeff (k+1) R*((k:ℝ)+1) = (t-k)*PowerSeries.coeff k R := by
    have he := congrArg (PowerSeries.coeff k) hR
    rw [mul_add,mul_one,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_derivative] at he
    cases k with
    | zero => simpa using he
    | succ k =>
        rw [PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_derivative] at he
        push_cast at he ⊢
        linarith only [he]
  apply PowerSeries.ext
  intro k
  induction k with
  | zero => simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
  | succ k ih =>
      have hp := h P hP k
      have hq := h Q hQ k
      rw [ih] at hp
      exact mul_right_cancel₀ (by positivity : (k:ℝ)+1 ≠ 0) (hp.trans hq.symm)

/-- Arbitrary real binomial powers are the formal exponential of the
scaled logarithm, before evaluating any contour. -/
theorem binomialSeries_eq_exp_log (t : ℝ) :
    PowerSeries.binomialSeries ℝ t =
      (PowerSeries.exp ℝ).subst (PowerSeries.C t*PowerSeries.log ℝ) := by
  let G : PowerSeries ℝ := PowerSeries.C t*PowerSeries.log ℝ
  have hG : G.constantCoeff = 0 := by simp [G]
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hG
  apply normalized_solution_unique t _ _ (derivative_binomialSeries t)
  · rw [PowerSeries.derivative_subst hs,PowerSeries.derivative_exp,mul_assoc]
    have h : PowerSeries.derivative G*(1+PowerSeries.X)=PowerSeries.C t := by
      change PowerSeries.derivative (PowerSeries.C t*PowerSeries.log ℝ)*(1+PowerSeries.X) = _
      simp only [Derivation.leibniz,PowerSeries.derivative_C,smul_eq_mul,mul_zero,add_zero]
      rw [mul_assoc,PowerSeries.derivative_log_mul_one_add_X,mul_one]
    rw [h,mul_comm]
  · rw [PowerSeries.binomialSeries_constantCoeff,PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero hG,PowerSeries.constantCoeff_exp,map_one]

end
end Foulkes.FixedScale.CountCurve
