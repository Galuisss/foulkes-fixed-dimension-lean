import Foulkes.Transition.CountAnalyticMoments

namespace Foulkes.FixedScale.Transition

open CountCurve
noncomputable section

/-- Complex pressure for the mixed positive-color partition function. -/
def complexMixedColorPressure {r : ℕ} (x : Configuration r) (t : ℝ)
    (u : Fin (r+2) → ℂ) (z : ℂ) : ℂ :=
  (1-t)*complexPositiveCountPressure x.a u z+t*complexPositiveCountPressure x.b u z

private theorem countShift_admissible {r d : ℕ} {u : Fin (r+2) → ℂ} {z : ℂ} {R : ℝ}
    (h : ∀ i : PositiveAlphabet r d, ‖z*positiveWeight u i‖*Real.exp R < 1)
    {w : ℂ} (hw : ‖w‖ ≤ R) : ∀ i : PositiveAlphabet r d, ‖z*Complex.exp w*positiveWeight u i‖ < 1 := by
  intro i
  rw [mul_right_comm z, norm_mul]
  refine (mul_le_mul_of_nonneg_left ((Complex.norm_exp_le_exp_norm _).trans
    (Real.exp_le_exp.mpr hw)) (norm_nonneg _)).trans_lt (h i)

/-- The polynomial-in-count terms in the central expansion of the actual
mixed curve are exactly the centered derivatives of its analytic
positive-color partition function. -/
theorem iteratedDeriv_mixedColorMoments {r : ℕ} (x : Configuration r)
    (u : Fin (r+2) → ℂ) (z : ℂ) (t s R : ℝ) (hR : 0 < R)
    (h₀ : ∀ i : PositiveAlphabet r x.a, ‖z*positiveWeight u i‖*Real.exp R < 1)
    (h₁ : ∀ i : PositiveAlphabet r x.b, ‖z*positiveWeight u i‖*Real.exp R < 1)
    (k : ℕ) :
    iteratedDeriv k (fun w : ℂ => Complex.exp (-(s:ℂ)*w)*
      Complex.exp (complexMixedColorPressure x t u (z*Complex.exp w))) 0 =
      ∑' j, (z^j*MvPolynomial.eval₂Hom Complex.ofRealHom u (mixedColorCoeff x j t)) * ((j:ℂ)-s)^k := by
  let P := (PowerSeries.binomialSeries ℝ (1-t)).subst (colors r x.a-1)
  let Q := (PowerSeries.binomialSeries ℝ t).subst (colors r x.b-1)
  have h := iteratedDeriv_centered_evalCountSeries u z (P*Q)
    (fun w => Complex.exp (complexMixedColorPressure x t u (z*Complex.exp w))) s R hR
    (fun w hw => eval_mixedColorProduct_hasSum u (z*Complex.exp w) t
      (countShift_admissible h₀ hw) (countShift_admissible h₁ hw)) k
  have hC (j : ℕ) : PowerSeries.coeff j (P*Q) = mixedColorCoeff x j t :=
    (coeff_fractionalPair_eq_subst j t).symm
  simpa only [coeff_evalCountSeries,hC] using h

/-- Terms carrying the positive-color logarithmic insertion also become
centered analytic derivatives, at every finite Taylor order. -/
theorem iteratedDeriv_mixedColorInsertionMoments {r : ℕ} (x : Configuration r)
    (u : Fin (r+2) → ℂ) (z : ℂ) (t s R : ℝ) (hR : 0 < R)
    (h₀ : ∀ i : PositiveAlphabet r x.a, ‖z*positiveWeight u i‖*Real.exp R < 1)
    (h₁ : ∀ i : PositiveAlphabet r x.b, ‖z*positiveWeight u i‖*Real.exp R < 1)
    (k : ℕ) :
    iteratedDeriv k (fun w : ℂ => Complex.exp (-(s:ℂ)*w)*
      (Complex.exp (complexMixedColorPressure x t u (z*Complex.exp w)) *
        (complexPositiveCountPressure x.b u (z*Complex.exp w) -
          complexPositiveCountPressure x.a u (z*Complex.exp w)))) 0 =
      ∑' j, (z^j*MvPolynomial.eval₂Hom Complex.ofRealHom u (mixedColorDerivative x j t)) *
        ((j:ℂ)-s)^k := by
  let P := (PowerSeries.binomialSeries ℝ (1-t)).subst (colors r x.a-1)
  let Q := (PowerSeries.binomialSeries ℝ t).subst (colors r x.b-1)
  let D := PowerSeries.logOf (colors r x.b)-PowerSeries.logOf (colors r x.a)
  have h := iteratedDeriv_centered_evalCountSeries u z ((P*Q)*D)
    (fun w => Complex.exp (complexMixedColorPressure x t u (z*Complex.exp w)) *
      (complexPositiveCountPressure x.b u (z*Complex.exp w) -
        complexPositiveCountPressure x.a u (z*Complex.exp w))) s R hR
    (fun w hw => eval_mixedColorInsertion_hasSum u (z*Complex.exp w) t
      (countShift_admissible h₀ hw) (countShift_admissible h₁ hw)) k
  simpa only [coeff_evalCountSeries,mixedColorDerivative,P,Q,D] using h

end
end Foulkes.FixedScale.Transition
