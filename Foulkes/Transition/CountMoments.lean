import Foulkes.Transition.LogColors

namespace Foulkes.FixedScale.CountCurve

open Finset
open scoped BigOperators PowerSeries
noncomputable section

variable {A : Type*} [CommRing A]

/-- The Euler derivative centered at count s. -/
def centeredCountOperator (s : A) (P : PowerSeries A) : PowerSeries A :=
  PowerSeries.X * PowerSeries.derivative P-PowerSeries.C s*P

@[simp] theorem coeff_centeredCountOperator (s : A) (P : PowerSeries A) (j : ℕ) :
    PowerSeries.coeff j (centeredCountOperator s P) =
      ((j:A)-s)*PowerSeries.coeff j P := by
  unfold centeredCountOperator
  rw [map_sub,PowerSeries.coeff_C_mul]
  cases j with
  | zero => simp
  | succ j =>
    rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,sub_mul,mul_comm]
    push_cast
    ring

theorem coeff_iterate_centeredCountOperator (s : A) (P : PowerSeries A) (j k : ℕ) :
    PowerSeries.coeff j ((centeredCountOperator s)^[k] P) =
      ((j:A)-s)^k*PowerSeries.coeff j P := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply',coeff_centeredCountOperator,ih,pow_succ']
      ring

/-- Insertion of any polynomial in the centered count is an exact
finite linear combination of derivatives on the count contour. -/
theorem coeff_polynomial_countOperator (s : A) (P : PowerSeries A) (j k : ℕ)
    (c : ℕ → A) :
    PowerSeries.coeff j (∑ i ∈ range k, PowerSeries.C (c i)*((centeredCountOperator s)^[i] P)) =
      (∑ i ∈ range k, c i*((j:A)-s)^i)*PowerSeries.coeff j P := by
  rw [map_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [PowerSeries.coeff_C_mul,coeff_iterate_centeredCountOperator,mul_assoc]

/-- After division by the normalized Euler product, the count moments
are generated recursively from the logarithmic count derivative.
The initial term D allows a differentiated pressure insertion. -/
def logarithmicCountMoment (s : A) (L D : PowerSeries A) : ℕ → PowerSeries A
  | 0 => D
  | k+1 =>
      PowerSeries.X * PowerSeries.derivative (logarithmicCountMoment s L D k) +
        (PowerSeries.X * PowerSeries.derivative L-PowerSeries.C s) * logarithmicCountMoment s L D k

theorem iterate_centeredCountOperator_mul_of_logarithm
    (s : A) (P L D : PowerSeries A)
    (hL : PowerSeries.derivative L * P = PowerSeries.derivative P) (k : ℕ) :
    (centeredCountOperator s)^[k] (P*D) = P*logarithmicCountMoment s L D k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply',ih,logarithmicCountMoment,centeredCountOperator,
        Derivation.leibniz,smul_eq_mul,smul_eq_mul,← hL]
      ring

/-- Logarithmic count moments for the genuine Euler logarithm. -/
theorem iterate_centeredCountOperator_mul_logOf [Algebra ℚ A]
    (s : A) (P D : PowerSeries A) (hP : P.constantCoeff = 1) (k : ℕ) :
    (centeredCountOperator s)^[k] (P*D) =
      P*logarithmicCountMoment s (PowerSeries.logOf P) D k :=
  iterate_centeredCountOperator_mul_of_logarithm s P _ D (derivative_logOf_mul_self P hP) k

end
end Foulkes.FixedScale.CountCurve
