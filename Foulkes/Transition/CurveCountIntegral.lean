import Foulkes.Transition.CurveIntegral

namespace Foulkes.FixedScale.Transition

open Finset MeasureTheory CountCurve
open scoped BigOperators
noncomputable section

local instance : Fact (0 < (2:ℝ)*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

/-- The holomorphic extension of the zero-color logarithm agrees with
the finite axis logarithm at the retained integer counts. -/
theorem axisLogComplex_eq_axisSeriesLog {p : ℂ} (d n j : ℕ) (hj : j ≤ n) :
    axisLogComplex p d n j 0 = axisSeriesLog (Complex.exp p) d (n-j) := by
  unfold axisLogComplex axisNumeratorAt axisSeriesLog
  congr 1
  · apply sum_congr rfl
    intro k _
    have he : p*((n:ℂ)+k+1-(j:ℝ)-0) = ((n-j+k+1:ℕ):ℂ)*p := by
      push_cast [Nat.cast_sub hj]
      ring
    rw [he,Complex.exp_nat_mul]
  · apply sum_congr rfl
    intro k _
    have he : p*((0:ℕ)+k+1-(0:ℝ)-0 : ℂ) = ((k+1:ℕ):ℂ)*p := by
      push_cast
      ring
    rw [he,Complex.exp_nat_mul]

private theorem continuous_complexPressure_count {r d : ℕ} (y : Fin (r+2) → ℂ)
    (z : ℂ) (hz : ∀ i : PositiveAlphabet r d, ‖z*positiveWeight y i‖ < 1) :
    Continuous (fun α : Angle => complexPositiveCountPressure d y (z*fourier 1 α)) := by
  unfold complexPositiveCountPressure
  apply continuous_finsetSum
  intro i _
  apply Continuous.neg
  rw [continuous_iff_continuousAt]
  intro α
  apply ContinuousAt.clog
  · exact (continuous_const.sub ((continuous_const.mul (fourier 1).continuous).mul_const _)).continuousAt
  · apply Complex.mem_slitPlane_of_norm_lt_one (z := -(z*fourier 1 α*positiveWeight y i))
    have hphase : ‖(fourier 1 α:ℂ)‖ = 1 := Circle.norm_coe _
    simpa only [norm_neg,norm_mul,hphase,mul_one] using hz i

/-- The exact count-contour formula for each negative derivative
summand of the actual mixed interpolation, with the analytic insertion
used in the complex Taylor estimates. -/
theorem mixedTerm_negativeInsertion_eq_countIntegral {r : ℕ} (x : Configuration r)
    (p : ℂ) (y : Fin (r+2) → ℂ) (hy : y 0 = Complex.exp p) (z : ℂ)
    (t : ℝ) (j : ℕ) (hja : j ≤ x.a) (hjb : j ≤ x.b)
    (h₀ : ∀ i : PositiveAlphabet r x.a, ‖z*positiveWeight y i‖ < 1)
    (h₁ : ∀ i : PositiveAlphabet r x.b, ‖z*positiveWeight y i‖ < 1) :
    -(z^j * (axisMixInsertionValue x j t (y 0) * MvPolynomial.eval₂Hom Complex.ofRealHom y
        (mixedColorCoeff x j t) + axisMixValue x j t (y 0) * MvPolynomial.eval₂Hom Complex.ofRealHom y
        (mixedColorDerivative x j t))) =
      axisMixValue x j t (y 0) * ∫ α : Angle,
        Complex.exp ((1-t)*complexPositiveCountPressure x.a y (z*fourier 1 α) +
          t*complexPositiveCountPressure x.b y (z*fourier 1 α)) *
        complexCountInsertion x.a x.b p y (z*fourier 1 α) j 0 *
        fourier (-(j:ℤ)) α ∂AddCircle.haarAddCircle := by
  let E (α : Angle) :=
    Complex.exp ((1-t)*complexPositiveCountPressure x.a y (z*fourier 1 α) +
      t*complexPositiveCountPressure x.b y (z*fourier 1 α))
  let D (α : Angle) :=
    complexPositiveCountPressure x.b y (z*fourier 1 α) -
      complexPositiveCountPressure x.a y (z*fourier 1 α)
  let G (α : Angle) := (fourier (-(j:ℤ)) α:ℂ)
  let L := axisSeriesLog (y 0) x.a (x.b-j)-axisSeriesLog (y 0) x.b (x.a-j)
  let A := axisMixValue x j t (y 0)
  let μ := (AddCircle.haarAddCircle : Measure Angle)
  have hL :
      -(z^j * (axisMixInsertionValue x j t (y 0)* MvPolynomial.eval₂Hom Complex.ofRealHom y
        (mixedColorCoeff x j t) + A * MvPolynomial.eval₂Hom Complex.ofRealHom y
        (mixedColorDerivative x j t))) =
      A * (L * (z^j * MvPolynomial.eval₂Hom Complex.ofRealHom y (mixedColorCoeff x j t)) -
        z^j * MvPolynomial.eval₂Hom Complex.ofRealHom y (mixedColorDerivative x j t)) := by
    unfold axisMixInsertionValue L
    change -(z^j * (A * _ * _ + A * _)) = _
    ring
  rw [hL]
  change A * (L * (z^j * _) - z^j * _) = A * ∫ α, E α *
    complexCountInsertion x.a x.b p y (z*fourier 1 α) j 0 * G α ∂μ
  have hC : z^j * MvPolynomial.eval₂Hom Complex.ofRealHom y (mixedColorCoeff x j t) =
      ∫ α, E α*G α ∂μ :=
    mixedColorCoeff_eq_countIntegral y z t j h₀ h₁
  have hD : z^j * MvPolynomial.eval₂Hom Complex.ofRealHom y (mixedColorDerivative x j t) =
      ∫ α, E α*D α*G α ∂μ :=
    mixedColorInsertion_eq_countIntegral y z t j h₀ h₁
  rw [hC,hD]
  congr 1
  have hE : Continuous E :=
    ((continuous_const.mul (continuous_complexPressure_count y z h₀)).add
      (continuous_const.mul (continuous_complexPressure_count y z h₁))).cexp
  have hDcont : Continuous D :=
    (continuous_complexPressure_count y z h₁).sub (continuous_complexPressure_count y z h₀)
  have hG : Continuous G := (fourier _).continuous
  have hAxis : Integrable (fun α => L*(E α*G α)) μ :=
    (continuous_const.mul (hE.mul hG)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hColor : Integrable (fun α => E α*D α*G α) μ :=
    ((hE.mul hDcont).mul hG).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul,← integral_sub hAxis hColor]
  apply integral_congr_ae
  refine ae_of_all _ fun α => ?_
  dsimp only [complexCountInsertion]
  rw [axisLogComplex_eq_axisSeriesLog _ _ _ hjb,
    axisLogComplex_eq_axisSeriesLog _ _ _ hja,← hy]
  change L*(E α*G α) - E α*D α*G α = E α*(L-D α)*G α
  ring

end
end Foulkes.FixedScale.Transition
