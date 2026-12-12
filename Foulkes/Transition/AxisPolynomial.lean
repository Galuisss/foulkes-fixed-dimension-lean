import Foulkes.Transition.AxisSeries
import Foulkes.Transition.LogColors
import Mathlib.Algebra.Polynomial.Roots

namespace Foulkes.FixedScale.Transition

open Finset Polynomial Foulkes.Finite
open scoped BigOperators Classical
noncomputable section

/-- The exact univariate polynomial carrying the axis coefficient. -/
def axisPolynomial (d n : ℕ) : ℤ[X] :=
  completeWeight (fun i : Fin (d+1) => Polynomial.X^i.val) n

/-- Numerator and denominator factors of the axis Gaussian binomial. -/
def axisFactors (d n : ℕ) : ℤ[X] :=
  ∏ i ∈ range d, (1-Polynomial.X^(n+i+1))

theorem axisPolynomial_eval_complex (d n : ℕ) (q : ℂ) :
    (axisPolynomial d n).eval₂ (Int.castRingHom ℂ) q = geometricComplete q d n := by
  change Polynomial.eval₂RingHom (Int.castRingHom ℂ) q (axisPolynomial d n) = _
  rw [axisPolynomial,completeWeight_map]
  simp [geometricComplete]

/-- The univariate polynomial agrees with the actual first-row count
coefficient under substitution of the second-row letter. -/
theorem axisPolynomial_eval_spatial (r d n : ℕ) :
    (axisPolynomial d n).eval₂ (Int.castRingHom (CountCurve.R r)) (MvPolynomial.X 0) =
      PowerSeries.coeff n (CountCurve.axis r d) := by
  change Polynomial.eval₂RingHom (Int.castRingHom (CountCurve.R r)) (MvPolynomial.X 0)
    (axisPolynomial d n) = _
  rw [axisPolynomial,completeWeight_map,axis_eq_completeSeries]
  simp [completeWeight]

@[simp] theorem axisPolynomial_eval_zero (d n : ℕ) : (axisPolynomial d n).eval 0 = 1 := by
  rw [axisPolynomial]
  change Polynomial.evalRingHom 0 _ = _
  rw [completeWeight_map]
  unfold completeWeight completeSeries
  have hx : Polynomial.evalRingHom (0:ℤ) Polynomial.X = 0 := by simp
  simp only [map_pow,hx,Fin.prod_univ_succ,Fin.val_zero,pow_zero,Fin.val_succ]
  have h0 : weightGeom (0:ℤ) = 1 := by
    apply PowerSeries.ext
    intro j
    cases j <;> simp
  simp only [zero_pow (Nat.succ_ne_zero _),h0,prod_const_one,mul_one,coeff_weightGeom,one_pow]

/-- The Gaussian-binomial product identity holds over the integer
polynomial ring, including at singular evaluations after clearing factors. -/
theorem axisPolynomial_mul_factors (d n : ℕ) :
    axisPolynomial d n * axisFactors d 0 = axisFactors d n := by
  apply (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective)
  apply Polynomial.eq_of_infinite_eval_eq
  let u (k : ℕ) : ℂ := (1 : ℂ)/(k+2)
  have hu : Function.Injective u := by
    intro k l he
    have hk : (k:ℂ)+2 ≠ 0 := by exact_mod_cast (show k+2 ≠ 0 by omega)
    have hl : (l:ℂ)+2 ≠ 0 := by exact_mod_cast (show l+2 ≠ 0 by omega)
    change (1:ℂ)/((k:ℂ)+2) = 1/((l:ℂ)+2) at he
    have hEq := (div_eq_div_iff hk hl).mp he
    simp only [one_mul,add_right_cancel_iff] at hEq
    exact_mod_cast hEq.symm
  apply (Set.infinite_range_of_injective hu).mono
  rintro q ⟨k,rfl⟩
  have hn : ‖u k‖ < 1 := by
    unfold u
    rw [norm_div,norm_one,← Complex.ofReal_natCast,← Complex.ofReal_ofNat,← Complex.ofReal_add,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)+2)]
    exact div_lt_one (by positivity) |>.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have hq (i : ℕ) : (u k)^(i+1) ≠ 1 := by
    intro hi
    have hN := congrArg norm hi
    rw [norm_pow,norm_one] at hN
    exact (pow_lt_one₀ (norm_nonneg _) hn (Nat.succ_ne_zero i)).ne hN
  have hd : ∏ i ∈ range d, (1-(u k)^(i+1)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hq i).symm
  have h := geometricComplete_eq_qBinomial hq d n
  rw [show qBinomial (u k) d n=qBinomial (u k) n d by simp [qBinomial,add_comm,mul_comm],
    qBinomial_eq_prod hq,prod_div_distrib] at h
  rw [Set.mem_ofPred_eq,Polynomial.map_mul,Polynomial.eval_mul,Polynomial.eval_map,
    axisPolynomial_eval_complex]
  have hF (e : ℕ) : ((axisFactors d e).map (Int.castRingHom ℂ)).eval (u k) =
      ∏ i ∈ range d, (1-(u k)^(e+i+1)) := by
    rw [Polynomial.eval_map]
    change Polynomial.eval₂RingHom (Int.castRingHom ℂ) (u k) (axisFactors d e) = _
    simp [axisFactors]
  rw [hF,hF,h]
  simp only [Nat.zero_add]
  exact div_mul_cancel₀ _ hd

end
end Foulkes.FixedScale.Transition
