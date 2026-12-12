import Foulkes.FixedScale.CountCurve
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace Foulkes.FixedScale.CountCurve

open Polynomial Finset
open scoped BigOperators
noncomputable section

variable {A B : Type*} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

/-- A coefficientwise linear map on univariate polynomials. -/
def mapCoefficients (L : A →ₗ[ℝ] B) (P : A[X]) : B[X] :=
  P.sum (fun j c => Polynomial.monomial j (L c))

theorem eval_mapCoefficients (L : A →ₗ[ℝ] B) (P : A[X]) (θ : ℝ) :
    (mapCoefficients L P).eval (algebraMap ℝ B θ) =
      L (P.eval (algebraMap ℝ A θ)) := by
  rw [mapCoefficients,Polynomial.sum,Polynomial.eval_finsetSum,Polynomial.eval_eq_sum,
    Polynomial.sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.eval_monomial, ← map_pow, ← map_pow, mul_comm (L _), mul_comm (P.coeff j)]
  simpa only [Algebra.smul_def] using (L.map_smul (θ^j) (P.coeff j)).symm

/-- The finite binomial interpolation with polynomial parameter T. -/
def fractionalPolynomial (P : A) (N : ℕ) (T : A[X]) : A[X] :=
  1 + T * (Polynomial.C P-1) +
    ∑ k ∈ range N, (∏ i ∈ range (k+2), (T-Polynomial.C (algebraMap ℝ A (i:ℝ)))) *
      Polynomial.C (algebraMap ℝ A (((k+2).factorial:ℝ)⁻¹)) *
        (Polynomial.C P-1)^(k+2)

theorem fractionalPolynomial_eval (P : A) (N : ℕ) (T : A[X]) (θ t : ℝ)
    (hT : T.eval (algebraMap ℝ A θ) = algebraMap ℝ A t) :
    (fractionalPolynomial P N T).eval (algebraMap ℝ A θ) = fractional P N t := by
  simp only [fractionalPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_finsetSum,Polynomial.eval_prod,
    Polynomial.eval_pow,hT,fractional,div_eq_mul_inv,map_mul,map_prod,map_sub]

private def countCoeffLinear (r j : ℕ) : PowerSeries (R r) →ₗ[ℝ] R r :=
  (PowerSeries.coeff (R:=R r) j).restrictScalars ℝ

/-- The linear map performing the first-row Weyl coefficient extraction. -/
def extractLinear {r : ℕ} (x : Configuration r) : R r →ₗ[ℝ] ℝ where
  toFun := extract x
  map_add' P Q := by
    simp only [extract,mul_add,add_mul,AddMonoidAlgebra.coeff_add]
    rfl
  map_smul' t P := by
    simp only [extract,Algebra.smul_def, ← MvPolynomial.C_eq_algebraMap]
    rw [show
        realMap r (∏ i : Fin (r+2), (1-MvPolynomial.X i)) * (MvPolynomial.C t * P) *
          realMap r (Foulkes.Finite.stripAlternant (Foulkes.Finite.weightStaircase (r+2))) =
        MvPolynomial.C t *
          (realMap r (∏ i : Fin (r+2), (1-MvPolynomial.X i)) * P *
            realMap r (Foulkes.Finite.stripAlternant (Foulkes.Finite.weightStaircase (r+2)))) by
      ring, MvPolynomial.coeff_C_mul]
    rfl

private def mixedPolynomial {r : ℕ} (x : Configuration r) (j : ℕ) : (R r)[X] :=
  let A := fractionalPolynomial (PowerSeries.coeff (x.b-j) (axis r x.a)) x.tailSize (1-X)
  let B := fractionalPolynomial (PowerSeries.coeff (x.a-j) (axis r x.b)) x.tailSize X
  let P := fractionalPolynomial (colors r x.a) j (1-X) * fractionalPolynomial (colors r x.b) j X
  mapCoefficients (countCoeffLinear r j) P * (A*B)

theorem mixedPolynomial_eval {r : ℕ} (x : Configuration r) (j : ℕ) (θ : ℝ) :
    (mixedPolynomial x j).eval (algebraMap ℝ (R r) θ) = mixedTerm x θ j := by
  simp only [mixedPolynomial,mixedTerm,Polynomial.eval_mul,eval_mapCoefficients]
  rw [fractionalPolynomial_eval _ _ _ θ (1-θ) (by simp),
    fractionalPolynomial_eval _ _ _ θ θ (by simp),
    fractionalPolynomial_eval _ _ _ θ (1-θ) (by simp),
    fractionalPolynomial_eval _ _ _ θ θ (by simp)]
  rfl

/-- A single real polynomial represents the actual truncated count curve. -/
def curvePolynomial {r : ℕ} (x : Configuration r) (J : ℕ) : ℝ[X] :=
  mapCoefficients (extractLinear x) (∑ j ∈ range (J+1), mixedPolynomial x j)

theorem curve_eq_eval_polynomial {r : ℕ} (x : Configuration r) (J : ℕ) (θ : ℝ) :
    curve x J θ = (curvePolynomial x J).eval θ := by
  have h : (algebraMap ℝ ℝ) θ = θ := rfl
  rw [curvePolynomial, ← h,eval_mapCoefficients,Polynomial.eval_finsetSum]
  simp only [mixedPolynomial_eval]
  rfl

theorem curve_hasDerivAt {r : ℕ} (x : Configuration r) (J : ℕ) (θ : ℝ) :
    HasDerivAt (curve x J) ((curvePolynomial x J).derivative.eval θ) θ := by
  have he : curve x J = fun θ => (curvePolynomial x J).eval θ :=
    funext (curve_eq_eval_polynomial x J)
  rw [he]
  exact (curvePolynomial x J).hasDerivAt θ

end
end Foulkes.FixedScale.CountCurve
