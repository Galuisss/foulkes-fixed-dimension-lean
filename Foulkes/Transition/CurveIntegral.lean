import Foulkes.Transition.AxisPressureSeries

namespace Foulkes.FixedScale.CountCurve

open Finset MeasureTheory Transition Foulkes.Finite
open scoped BigOperators
noncomputable section

/-- The spatial Weyl integral with a complex axis factor. -/
def axisExtractionIntegral {r : ℕ} (x : Configuration r) (P : R r)
    (ρ : Fin (r+2) → ℂ) (A : (Fin (r+2) → Angle) → ℂ) : ℂ :=
  let δ := weightStaircase (r+2)
  let m := stripExponent (fun i => x.rows i.succ+δ i)
  let D : R r := realMap r (∏ i, (1-MvPolynomial.X i))
  let V := realMap r (stripAlternant δ)
  ∫ θ, A θ*(D*P*V).eval₂ Complex.ofRealHom (angularPoint ρ θ) *
    angularCharacter (fun i => -(m i:ℤ)) θ ∂angularHaar (Fin (r+2))

/-- The complex analytic value of the normalized mixed axis series. -/
def axisMixValue {r : ℕ} (x : Configuration r) (j : ℕ) (t : ℝ) (q : ℂ) : ℂ :=
  Complex.exp ((1-t)*axisSeriesLog q x.a (x.b-j) + t*axisSeriesLog q x.b (x.a-j))

/-- The analytic mixed axis series after logarithmic insertion. -/
def axisMixInsertionValue {r : ℕ} (x : Configuration r) (j : ℕ) (t : ℝ) (q : ℂ) : ℂ :=
  axisMixValue x j t q * (axisSeriesLog q x.b (x.a-j)-axisSeriesLog q x.a (x.b-j))

/-- Exact spatial integral formula for the derivative of the actual
interpolated Weyl coefficient. The positive-color coefficients in these
integrals have the exact count inversion of `mixedColorCoeff_eq_countIntegral`
and `mixedColorInsertion_eq_countIntegral`. -/
theorem curveDerivative_mul_radius_eq_axisIntegrals {r : ℕ}
    (x : Configuration r) (J : ℕ) (t : ℝ) (ρ : Fin (r+2) → ℂ) (hρ : ‖ρ 0‖ < 1) :
    let m := stripExponent (fun i => x.rows i.succ+weightStaircase (r+2) i)
    ((deriv (curve x J) t:ℝ):ℂ)*(∏ i, ρ i^m i) =
      ∑ j ∈ range (J+1),
        (axisExtractionIntegral x (mixedColorCoeff x j t) ρ
          (fun θ => axisMixInsertionValue x j t (angularPoint ρ θ 0)) +
        axisExtractionIntegral x (mixedColorDerivative x j t) ρ
          (fun θ => axisMixValue x j t (angularPoint ρ θ 0))) := by
  dsimp only
  rw [(hasDerivAt_curve_insertions x J t).deriv]
  rw [Complex.ofReal_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [sum_add_distrib,Complex.ofReal_add,Complex.ofReal_sum,extractAxisLinear_apply,add_mul]
  have hpoint (θ : Fin (r+2) → Angle) : ‖angularPoint ρ θ 0‖ < 1 := by
    simpa [angularPoint] using hρ
  have hA := (axisMixSeries_eval_hasSum x j t (ρ 0) hρ).1
  have hB := (axisMixDerivative_eval_hasSum x j t (ρ 0) hρ).1
  have hA' (θ : Fin (r+2) → Angle) := (axisMixSeries_eval_hasSum x j t _ (hpoint θ)).2
  have hB' (θ : Fin (r+2) → Angle) := (axisMixDerivative_eval_hasSum x j t _ (hpoint θ)).2
  have h₀ := extract_axisSeries_eq_integral x (mixedColorCoeff x j t)
    (fun k => PowerSeries.coeff k (axisMixDerivative x j t)) ρ
    (fun θ => axisMixInsertionValue x j t (angularPoint ρ θ 0))
    (by simpa only [mul_comm] using hB) (fun θ => by
      simpa only [mul_comm,axisMixValue,axisMixInsertionValue] using hB' θ)
  have h₁ := extract_axisSeries_eq_integral x (mixedColorDerivative x j t)
    (fun k => PowerSeries.coeff k (axisMixSeries x j t)) ρ
    (fun θ => axisMixValue x j t (angularPoint ρ θ 0))
    (by simpa only [mul_comm] using hA) (fun θ => by
      simpa only [mul_comm,axisMixValue,axisSeriesLog] using hA' θ)
  simp only [axisExtractionIntegral]
  rw [← h₀,← h₁]
  simp only [Complex.ofReal_sum]

end
end Foulkes.FixedScale.CountCurve
