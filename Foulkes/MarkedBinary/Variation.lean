import Foulkes.MarkedBinary.Calculus
import Mathlib.RingTheory.Derivation.MapCoeffs

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

variable {A : Type*} [CommRing A] [Algebra ℂ A]

private theorem affine_eval_constant {σ : Type*} (F : MvPolynomial σ ℂ) (P U : σ → A) :
    (aeval (fun i => Polynomial.C (P i) + Polynomial.X * Polynomial.C (U i)) F).coeff 0 = aeval P F := by
  let cc : Polynomial A →ₐ[ℂ] A := (Polynomial.aeval (0:A)).restrictScalars ℂ
  let Q (i : σ) := Polynomial.C (P i) + Polynomial.X * Polynomial.C (U i)
  have he : cc.comp (aeval Q) = aeval P := by
    ext i
    simp [cc,Q]
  calc
    (aeval Q F).coeff 0 = cc (aeval Q F) := Polynomial.coeff_zero_eq_aeval_zero _
    _ = _ := DFunLike.congr_fun he F

/-- First Taylor coefficient at an algebra-valued point. -/
theorem first_variation {σ : Type*} (F : MvPolynomial σ ℂ) (P U : σ → A) :
    (aeval (fun i => Polynomial.C (P i) + Polynomial.X * Polynomial.C (U i)) F).coeff 1 =
      ∑ i ∈ F.vars, U i * aeval P (pderiv i F) := by
  let Q (i : σ) := Polynomial.C (P i) + Polynomial.X * Polynomial.C (U i)
  let D : Derivation ℂ (Polynomial A) (Polynomial A) := Polynomial.derivative'.restrictScalars ℂ
  have h := congrArg (fun T : Polynomial A => T.coeff 0) (derivation_aeval F Q D)
  have hD (T : Polynomial A) : D T = T.derivative := rfl
  have hQ (i : σ) : D (Q i) = Polynomial.C (U i) := by simp [hD,Q]
  rw [hD, Polynomial.coeff_derivative] at h
  simpa only [zero_add, Nat.cast_zero, Nat.cast_one, mul_one, Polynomial.finsetSum_coeff, hQ,
    Polynomial.coeff_C_mul, Q, affine_eval_constant] using h

/-- Extend a derivation on coefficients to the polynomial ring by fixing the
indeterminate. -/
def fixedParameterDerivation (D : Derivation ℂ A A) :
    Derivation ℂ (Polynomial A) (Polynomial A) :=
  PolynomialModule.equivPolynomialSelf.compDer D.mapCoeffs

@[simp] theorem fixedParameterDerivation_coeff (D : Derivation ℂ A A) (P : Polynomial A) (i : ℕ) :
    (fixedParameterDerivation D P).coeff i = D (P.coeff i) := by
  rfl

@[simp] theorem fixedParameterDerivation_C (D : Derivation ℂ A A) (s : A) :
    fixedParameterDerivation D (Polynomial.C s) = Polynomial.C (D s) := by
  ext n
  simp only [fixedParameterDerivation_coeff, Polynomial.coeff_C, apply_ite D, map_zero]

@[simp] theorem fixedParameterDerivation_X (D : Derivation ℂ A A) :
    fixedParameterDerivation D Polynomial.X = 0 := by
  ext n
  simp only [fixedParameterDerivation_coeff, Polynomial.coeff_X, apply_ite D, D.map_one_eq_zero,
    map_zero, ite_self, Polynomial.coeff_zero]

/-- Differentiating an infinitesimal covariance identity along a pencil gives
the covariance of the gradient, including the derivative of its direction. -/
theorem gradient_of_infinitesimal_covariance {σ : Type*}
    (F : MvPolynomial σ ℂ) (P U V : σ → A) (D : Derivation ℂ A A)
    (E : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (hE : E F = 0) (hU : ∀ j, D (U j) = 0)
    (hX : ∀ i, aeval (fun j => Polynomial.C (P j) + Polynomial.X * Polynomial.C (U j)) (E (X i)) =
      Polynomial.C (D (P i)) + Polynomial.X * Polynomial.C (V i)) :
    D (∑ j ∈ F.vars, U j * aeval P (pderiv j F)) +
      ∑ j ∈ F.vars, V j * aeval P (pderiv j F) = 0 := by
  let Q (j : σ) := Polynomial.C (P j) + Polynomial.X * Polynomial.C (U j)
  have hQ (j : σ) : fixedParameterDerivation D (Q j) = Polynomial.C (D (P j)) := by
    simp only [Q, map_add, fixedParameterDerivation_C, Derivation.leibniz, smul_eq_mul,
      fixedParameterDerivation_X, hU, map_zero, mul_zero, add_zero]
  have hchain := derivation_aeval F Q (fixedParameterDerivation D)
  simp only [hQ] at hchain
  have hsum : E F = ∑ j ∈ F.vars, E (X j) * pderiv j F := by
    simpa using derivation_aeval F X E
  have hz : aeval Q (E F) = 0 := by rw [hE,map_zero]
  rw [hsum] at hz
  have hX' (i : σ) : aeval Q (E (X i)) = Polynomial.C (D (P i)) + Polynomial.X * Polynomial.C (V i) :=
    hX i
  simp only [map_sum, map_mul, hX', add_mul, Finset.sum_add_distrib, mul_assoc] at hz
  rw [← hchain, ← Finset.mul_sum] at hz
  have he := congrArg (fun T : Polynomial A => T.coeff 1) hz
  simp only [Polynomial.coeff_add, fixedParameterDerivation_coeff,
    Polynomial.coeff_X_mul _ 0, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_zero] at he
  simpa only [Q, first_variation, affine_eval_constant] using he

end
end Foulkes.MarkedBinary
