import Foulkes.Transition.LogColors
import Foulkes.Transition.CountTails
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace Foulkes.FixedScale.Transition

open Finset Foulkes.Finite
open scoped BigOperators Classical
noncomputable section

private theorem hasSum_logFactor {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ => w^(n+1)/(n+1)) (-Complex.log (1-w)) := by
  have h := (Complex.hasSum_taylorSeries_log (z:=-w) (by simpa only [norm_neg] using hw)).neg
  have he (n : ℕ) : -((-1:ℂ)^(n+1)*(-w)^n/n) = w^n/n := by
    rw [neg_pow w,pow_succ (-1) n]
    have hsign : ((-1:ℂ)^n)*(-1)*(((-1:ℂ)^n)*w^n) = -(w^n) := by
      calc
        _ = -(((-1:ℂ)^(n*2))*w^n) := by rw [pow_mul,pow_two]; ring
        _ = _ := by rw [Nat.mul_comm,pow_mul]; norm_num
    rw [hsign,neg_div,neg_neg]
  simp_rw [he,← sub_eq_add_neg] at h
  simpa using (hasSum_nat_add_iff' 1).mpr h

private theorem colors_constantCoeff (r d : ℕ) : (CountCurve.colors r d).constantCoeff = 1 := by
  rw [CountCurve.colors,map_prod]
  simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem log_subst_eq_logOf {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A]
    (P : PowerSeries A) (hP : P.constantCoeff = 1) :
    (PowerSeries.log ℝ).subst (P-1) = PowerSeries.logOf P := by
  rw [PowerSeries.logOf_eq, ← PowerSeries.map_log (algebraMap ℝ A),
    PowerSeries.map_algebraMap_eq_subst_X]
  have hp : (P-1).constantCoeff = 0 := by simp [hP]
  let hs := PowerSeries.HasSubst.of_constantCoeff_zero' hp
  rw [PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.X' hs,PowerSeries.subst_X hs]

/-- Logarithmic insertion for the actual positive-color factor, which
is the count extraction inside each summand of the curve. -/
theorem hasDerivAt_colorInterpolation {r a b j : ℕ} (L : CountCurve.R r →ₗ[ℝ] ℝ) (t : ℝ) :
    let P := CountCurve.colors r a
    let Q := CountCurve.colors r b
    let A₀ := (PowerSeries.binomialSeries ℝ (1-t)).subst (P-1)
    let A₁ := (PowerSeries.binomialSeries ℝ t).subst (Q-1)
    HasDerivAt (fun u => L (PowerSeries.coeff j
      (CountCurve.fractional P j (1-u)*CountCurve.fractional Q j u)))
      (L (PowerSeries.coeff j ((A₀*A₁)*(PowerSeries.logOf Q-PowerSeries.logOf P)))) t := by
  simpa only [log_subst_eq_logOf _ (colors_constantCoeff _ _)] using
    CountCurve.hasDerivAt_fractionalPair_coeff _ _ (colors_constantCoeff r a)
      (colors_constantCoeff r b) L t (Nat.le_succ j)

/-- Log coefficients evaluate to sums over the original color alphabet
with the logarithmic divisor, at arbitrary complex spatial arguments. -/
theorem coeff_logOf_colors_eval {r d : ℕ} (u : Fin (r+2) → ℂ) (n : ℕ) :
    (MvPolynomial.eval₂Hom Complex.ofRealHom u)
      (PowerSeries.coeff (n+1) (PowerSeries.logOf (CountCurve.colors r d))) =
      ∑ i : PositiveAlphabet r d, positiveWeight u i^(n+1)/(n+1) := by
  rw [CountCurve.logOf_colors_eq_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [CountCurve.coeff_logOf_weightGeom_succ,Algebra.smul_def,map_mul,map_pow,eval_positiveWeight]
  rw [RingHom.map_rat_algebraMap,div_eq_mul_inv,mul_comm]
  push_cast
  rfl

/-- Upon evaluation on the count contour, the formal color logarithm
is the convergent sum of the actual complex Euler logarithms. -/
theorem hasSum_evaluated_colorLog {r d : ℕ} (u : Fin (r+2) → ℂ) (z : ℂ)
    (hz : ∀ i : PositiveAlphabet r d, ‖z*positiveWeight u i‖ < 1) :
    HasSum (fun n : ℕ => z^(n+1) *
      (MvPolynomial.eval₂Hom Complex.ofRealHom u)
        (PowerSeries.coeff (n+1) (PowerSeries.logOf (CountCurve.colors r d))))
      (∑ i : PositiveAlphabet r d, -Complex.log (1-z*positiveWeight u i)) := by
  have h := hasSum_sum (s:=univ) (fun i _ => hasSum_logFactor (hz i))
  convert h using 1
  funext n
  rw [coeff_logOf_colors_eval,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_pow,mul_div_assoc']

end
end Foulkes.FixedScale.Transition
