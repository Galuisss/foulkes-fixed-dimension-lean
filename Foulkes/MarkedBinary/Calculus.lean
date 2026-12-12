import Foulkes.MarkedBinary.CoefficientGradient

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

/-- Chain rule for a coefficient equation at an arbitrary algebra-valued point. -/
theorem derivation_aeval {σ A : Type*} [CommRing A] [Algebra ℂ A]
    (F : MvPolynomial σ ℂ) (P : σ → A) (D : Derivation ℂ A A) :
    D (aeval P F) = ∑ i ∈ F.vars, D (P i) * aeval P (pderiv i F) := by
  let f : MvPolynomial σ ℂ →ₐ[ℂ] A := aeval P
  let : Algebra (MvPolynomial σ ℂ) A := f.toAlgebra
  have hsmul (T : MvPolynomial σ ℂ) (z : A) : T • z = f T * z := rfl
  let D' : Derivation ℂ (MvPolynomial σ ℂ) A := {
    toLinearMap := D.toLinearMap.comp f.toLinearMap
    map_one_eq_zero' := by simp
    leibniz' := by
      intro a b
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Derivation.coeFn_coe,
        map_mul, hsmul]
      exact D.leibniz (f a) (f b) }
  let E (i : σ) : Derivation ℂ (MvPolynomial σ ℂ) A := {
    toLinearMap := f.toLinearMap.comp (pderiv i).toLinearMap
    map_one_eq_zero' := by simp
    leibniz' := by
      intro a b
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Derivation.coeFn_coe,
        pderiv_mul, map_add, map_mul, hsmul]
      ring }
  let D'' : Derivation ℂ (MvPolynomial σ ℂ) A := ∑ i ∈ F.vars, D (P i) • E i
  have hsum (T : MvPolynomial σ ℂ) : D'' T = ∑ i ∈ F.vars, D (P i) * E i T := by
    simp only [D'', ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap,
      LinearMap.sum_apply]
    rfl
  have heq : D' F = D'' F := by
    apply derivation_eq_of_forall_mem_vars
    intro i hi
    have hX (j : σ) : E j (X i) = if i=j then 1 else 0 := by
      change f ((pderiv j) (X i)) = _
      simp [pderiv_X, Pi.single_apply, f]
    simp only [hsum, hX, mul_ite,
      mul_zero, mul_one]
    rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr (fun hn => False.elim (hn hi))]
    change D (f (X i)) = D (P i)
    simp [f]
  rw [hsum] at heq
  exact heq

/-- A derivation preserves every polynomial substitution for which it preserves
the substitutions of the variables. -/
theorem derivation_aeval_intertwine {σ A : Type*} [CommRing A] [Algebra ℂ A]
    (F : MvPolynomial σ ℂ) (P : σ → A) (D : Derivation ℂ A A)
    (E : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (hX : ∀ i, D (P i) = aeval P (E (X i))) :
    D (aeval P F) = aeval P (E F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp [hF,hG]
  | mul_X F i hF =>
    simp only [map_mul, Derivation.leibniz, map_add, smul_eq_mul, aeval_X, hX, hF]

end
end Foulkes.MarkedBinary
