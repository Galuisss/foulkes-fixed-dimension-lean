import Foulkes.MarkedBinary.Polarization
import Foulkes.MarkedBinary.Variation

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

private def formPencil {σ R : Type*} [CommRing R] (P U : MvPolynomial σ R) :
    MvPolynomial σ (Polynomial R) :=
  MvPolynomial.map Polynomial.C P + C Polynomial.X * MvPolynomial.map Polynomial.C U

private theorem formPencil_coeff {σ R : Type*} [CommRing R] (P U : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (formPencil P U).coeff d = Polynomial.C (P.coeff d) + Polynomial.X * Polynomial.C (U.coeff d) := by
  simp only [formPencil, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_map]

private theorem mul_formPencil {σ R : Type*} [CommRing R] (L P U : MvPolynomial σ R) :
    MvPolynomial.map Polynomial.C L * formPencil P U = formPencil (L*P) (L*U) := by
  simp only [formPencil, mul_add, map_mul]
  rw [mul_left_comm (MvPolynomial.map Polynomial.C L)]

private theorem formalLinear_homogeneous {b q : ℕ} (i : Fin b) :
    (formalLinear (q:=q) i).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro j _
  exact isHomogeneous_C_mul_X _ _

private theorem markedDirection_total_homogeneous {q n : ℕ} (J : Finset (Fin q)) {S : Binary}
    (hS : S.IsHomogeneous n) : (markedDirection J S).IsHomogeneous (J.card+n) := by
  have hprod : (∏ j ∈ J, X (Sum.inr j) : MvPolynomial (FormLetter q) ℂ).IsHomogeneous J.card := by
    simpa using IsHomogeneous.prod J (fun j => X (Sum.inr j) : Fin q → MvPolynomial (FormLetter q) ℂ)
      (fun _ => 1) (fun j _ => isHomogeneous_X _ _)
  exact hprod.mul hS.rename_isHomogeneous

private theorem formalSplit_factorize {b q : ℕ} (i : Fin b) :
    formalLinear i * (∏ j ∈ univ.erase i, formalLinear j) = (formalSplit : MvPolynomial (FormLetter q) _) :=
  Finset.mul_prod_erase univ formalLinear (mem_univ i)

theorem pderiv_other_factor_coeff {b q : ℕ} (i : Fin b) (h : Fin q)
    (s : Finset (Fin b)) (hi : i ∉ s) (d : FormIndex q) :
    pderiv (Sum.inr (i,h)) ((∏ j ∈ s, formalLinear j).coeff d : FactorPolynomial b q) = 0 := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    simp only [prod_empty, coeff_one]
    split_ifs <;> simp
  | @insert j s hs ih =>
    have hj : j ≠ i := fun eq => hi (eq ▸ mem_insert_self j s)
    have hni : i ∉ s := fun hm => hi (mem_insert_of_mem hm)
    have hzero (t : FormIndex q) :
        pderiv (Sum.inr (i,h)) ((formalLinear j).coeff t : FactorPolynomial b q) = 0 := by
      simp only [formalLinear,coeff_sum,coeff_C_mul,coeff_X,mul_ite,mul_one,mul_zero,map_sum]
      apply Finset.sum_eq_zero
      intro k _
      have hk : factorOccurrence j k ≠ (Sum.inr (i,h) : FactorVariable b q) := by
        cases k <;> simp [factorOccurrence, hj]
      split_ifs <;> simp [pderiv_X_of_ne hk]
    simp only [Finset.prod_insert hs, coeff_mul, map_sum, pderiv_mul, hzero, ih hni,
      mul_zero, zero_mul, add_zero, sum_const_zero]

/-- The derivative of the equation on a fixed linear factor times a
degree-(b-1) form, over a polynomial parameter. -/
def FactorDerivativeVanishes (b q : ℕ) (F : Equation q) : Prop :=
  ∀ (i : Fin b) (h : Fin q) (B : MvPolynomial (FormLetter q) (Polynomial (FactorPolynomial b q))),
    B.IsHomogeneous (b-1) →
    (∀ d, fixedParameterDerivation (pderiv (Sum.inr (i,h))) (B.coeff d) = 0) →
      fixedParameterDerivation (pderiv (Sum.inr (i,h)))
        (aeval (fun d => (MvPolynomial.map Polynomial.C (formalLinear i) * B).coeff d) F) = 0

/-- The first variation of the restriction to one factor gives exactly the
differentiated directional gradient that is used in the marker recursion. -/
theorem factor_direction_of_restriction {b q : ℕ} (F : Equation q)
    (vanish : FactorDerivativeVanishes b q F)
    (J : Finset (Fin q)) (h : Fin q) (i : Fin b)
    (S : Binary) (hJ : J.card+1 ≤ b) (hS : S.IsHomogeneous (b-(J.card+1))) :
    pderiv (Sum.inr (i,h))
      (universalGradient F (formalLinear i * MvPolynomial.map C (markedDirection J S))) = 0 := by
  let R := FactorPolynomial b q
  let P : MvPolynomial (FormLetter q) R := ∏ j ∈ univ.erase i, formalLinear j
  let U : MvPolynomial (FormLetter q) R := MvPolynomial.map C (markedDirection J S)
  have hP : P.IsHomogeneous (b-1) := by
    have he := IsHomogeneous.prod (univ.erase i) (fun j => formalLinear (q:=q) j)
      (fun _ => 1) (fun j _ => formalLinear_homogeneous j)
    simpa [P,card_erase_of_mem (mem_univ i)] using he
  have hU : U.IsHomogeneous (b-1) := by
    have he := markedDirection_total_homogeneous J hS
    have hn : J.card + (b-(J.card+1)) = b-1 := by omega
    rw [hn] at he
    exact he.map C
  have hB : (formPencil P U).IsHomogeneous (b-1) :=
    (hP.map Polynomial.C).add ((hU.map Polynomial.C).C_mul _)
  have hconst (d : FormIndex q) :
      fixedParameterDerivation (pderiv (Sum.inr (i,h))) ((formPencil P U).coeff d) = 0 := by
    rw [formPencil_coeff]
    have hP' : pderiv (Sum.inr (i,h)) (P.coeff d) = 0 :=
      pderiv_other_factor_coeff i h (univ.erase i) (notMem_erase i univ) d
    have hU' : pderiv (Sum.inr (i,h)) (U.coeff d) = 0 := by
      simp only [U, coeff_map]
      exact pderiv_C
    simp only [map_add, fixedParameterDerivation_C, hP', hU', map_zero, Derivation.leibniz,
      smul_eq_mul, fixedParameterDerivation_X, mul_zero, add_zero]
  have hp := vanish i h (formPencil P U) hB hconst
  rw [mul_formPencil, formalSplit_factorize] at hp
  have hp' := congrArg (fun T : Polynomial R => T.coeff 1) hp
  change pderiv (Sum.inr (i,h))
    ((aeval (fun d => (formPencil formalSplit (formalLinear i*U)).coeff d) F).coeff 1) = 0 at hp'
  simp only [formPencil_coeff, first_variation] at hp'
  exact hp'

/-- Concrete mixed polarization for the coefficient gradient. -/
theorem polar_of_factor_restriction {b q : ℕ} (F : Equation q) (hqb : q ≤ b)
    (mark : ∀ h, F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1)
    (vanish : FactorDerivativeVanishes b q F)
    (J : Finset (Fin q)) (h : Fin q) (hh : h ∉ J) (i : Fin b)
    (S : Binary) (hS : S.IsHomogeneous (b-(J.card+1)))
    (larger : ∀ k, k ∉ J → k ≠ h → coefficientGradient (b:=b) F (insert k J) S = 0) :
    directionEvaluation i (markedDerivative i h (coefficientGradient F J)) S +
      coefficientGradient F (insert h J) S = 0 := by
  have hJ : J.card+1 ≤ b := by
    rw [← card_insert_of_notMem hh]
    exact (Finset.card_le_univ _).trans (by simpa using hqb)
  exact polar_of_factor_direction F mark J h hh i S larger
    (factor_direction_of_restriction F vanish J h i S hJ hS)

end
end Foulkes.MarkedBinary
