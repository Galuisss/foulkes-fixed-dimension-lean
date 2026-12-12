import Foulkes.Transition.AxisCutoff
import Foulkes.Transition.CountFourier

namespace Foulkes.FixedScale.CountCurve

open Finset Polynomial
open scoped BigOperators Classical
noncomputable section

/-- The untruncated axis factor inside the count interpolation. -/
def axisMixSeries {r : ℕ} (x : Configuration r) (j : ℕ) (t : ℝ) : PowerSeries ℝ :=
  (PowerSeries.binomialSeries ℝ (1-t)).subst ((realAxisPolynomial x.a (x.b-j):PowerSeries ℝ)-1) *
    (PowerSeries.binomialSeries ℝ t).subst ((realAxisPolynomial x.b (x.a-j):PowerSeries ℝ)-1)

/-- The axis logarithm inserted by differentiation in the interpolation parameter. -/
def axisMixDerivative {r : ℕ} (x : Configuration r) (j : ℕ) (t : ℝ) : PowerSeries ℝ :=
  axisMixSeries x j t *
    (PowerSeries.logOf (realAxisPolynomial x.b (x.a-j):PowerSeries ℝ) -
      PowerSeries.logOf (realAxisPolynomial x.a (x.b-j):PowerSeries ℝ))

/-- The actual positive-color coefficient occurring in a mixed summand. -/
def mixedColorCoeff {r : ℕ} (x : Configuration r) (j : ℕ) (t : ℝ) : R r :=
  PowerSeries.coeff j (fractional (colors r x.a) j (1-t)*fractional (colors r x.b) j t)

/-- Formal count insertion for the mixed positive-color coefficient. -/
def mixedColorDerivative {r : ℕ} (x : Configuration r) (j : ℕ) (t : ℝ) : R r :=
  PowerSeries.coeff j (
    ((PowerSeries.binomialSeries ℝ (1-t)).subst (colors r x.a-1)*
      (PowerSeries.binomialSeries ℝ t).subst (colors r x.b-1)) *
        (PowerSeries.logOf (colors r x.b)-PowerSeries.logOf (colors r x.a)))

/-- Weyl coefficient extraction after multiplication by the kth axis power. -/
def extractAxisLinear {r : ℕ} (x : Configuration r) (k : ℕ) : R r →ₗ[ℝ] ℝ :=
  (extractLinear x).comp (LinearMap.mulLeft ℝ ((MvPolynomial.X 0 : R r)^k))

theorem extractAxisLinear_apply {r : ℕ} (x : Configuration r) (k : ℕ) (P : R r) :
    extractAxisLinear x k P = extract x ((MvPolynomial.X 0 : R r)^k*P) := rfl

private theorem curve_eq_sum_axisMix {r : ℕ} (x : Configuration r) (J : ℕ) (t : ℝ) :
    curve x J t =
      ∑ j ∈ range (J+1), ∑ k ∈ range (x.tailSize+1), PowerSeries.coeff k (axisMixSeries x j t) *
        extractAxisLinear x k (mixedColorCoeff x j t) := by
  change (extractLinear x) (∑ j ∈ range (J+1), mixedTerm x t j) = _
  rw [map_sum]
  apply sum_congr rfl
  intro j _
  change extract x (mixedTerm x t j) = _
  rw [mixedTerm_extract_eq_axisTrunc]
  change (extractLinear x) (Polynomial.aeval (MvPolynomial.X (0:Fin (r+2)) : R r)
      (PowerSeries.trunc (x.tailSize+1) (axisMixSeries x j t)) * mixedColorCoeff x j t) = _
  rw [Polynomial.aeval_def,PowerSeries.eval₂_trunc_eq_sum_range,Finset.sum_mul,map_sum]
  apply sum_congr rfl
  intro k _
  rw [mul_assoc,← Algebra.smul_def,LinearMap.map_smul,smul_eq_mul]
  rfl

private theorem hasDerivAt_axisMixCoeff {r : ℕ} (x : Configuration r) (j k : ℕ) (t : ℝ) :
    HasDerivAt (fun u => PowerSeries.coeff k (axisMixSeries x j u))
      (PowerSeries.coeff k (axisMixDerivative x j t)) t := by
  let A : PowerSeries ℝ := realAxisPolynomial x.a (x.b-j)
  let B : PowerSeries ℝ := realAxisPolynomial x.b (x.a-j)
  have hA := realAxisPolynomial_constant x.a (x.b-j)
  have hB := realAxisPolynomial_constant x.b (x.a-j)
  have he (u : ℝ) : PowerSeries.coeff k (fractional A k (1-u)*fractional B k u) =
      PowerSeries.coeff k (axisMixSeries x j u) := by
    rw [axisMixSeries,PowerSeries.coeff_mul,PowerSeries.coeff_mul]
    apply sum_congr rfl
    intro l hl
    rw [coeff_fractional_eq_subst A hA _ ((HasAntidiagonal.antidiagonal.fst_le hl).trans (Nat.le_succ _)),
      coeff_fractional_eq_subst B hB _ ((HasAntidiagonal.antidiagonal.snd_le hl).trans (Nat.le_succ _))]
  have H := hasDerivAt_fractionalPair_coeff A B hA hB (LinearMap.id : ℝ →ₗ[ℝ] ℝ) t (Nat.le_succ k)
  simpa only [LinearMap.id_apply,he,axisMixDerivative,axisMixSeries,Transition.log_subst_eq_logOf _ hA,
    Transition.log_subst_eq_logOf _ hB,A,B] using H

/-- Differentiation of the actual Weyl-extracted curve inserts the
difference of axis and color logarithms before finite coefficient readout. -/
theorem hasDerivAt_curve_insertions {r : ℕ} (x : Configuration r) (J : ℕ) (t : ℝ) :
    HasDerivAt (curve x J)
      (∑ j ∈ range (J+1), ∑ k ∈ range (x.tailSize+1), (
        (PowerSeries.coeff k (axisMixDerivative x j t))*extractAxisLinear x k (mixedColorCoeff x j t) +
        (PowerSeries.coeff k (axisMixSeries x j t))*extractAxisLinear x k (mixedColorDerivative x j t))) t := by
  rw [show curve x J = fun u => ∑ j ∈ range (J+1), ∑ k ∈ range (x.tailSize+1),
      PowerSeries.coeff k (axisMixSeries x j u)*extractAxisLinear x k (mixedColorCoeff x j u)
    from funext (curve_eq_sum_axisMix x J)]
  apply HasDerivAt.fun_sum
  intro j _
  apply HasDerivAt.fun_sum
  intro k _
  exact (hasDerivAt_axisMixCoeff x j k t).mul
    (Transition.hasDerivAt_colorInterpolation (extractAxisLinear x k) t)

end
end Foulkes.FixedScale.CountCurve
