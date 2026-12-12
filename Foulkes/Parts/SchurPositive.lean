import Foulkes.Parts.Pieri
import Foulkes.Finite.CharacterWeights
import Foulkes.Finite.YoungDegree

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite OAI.Problem346.FiniteCharacter Representation

noncomputable section

variable {t : ℕ}

/-- Nonnegative Weyl coefficients in the given variables. -/
def SchurPositive (p : P t) : Prop :=
  ∀ (l : Fin t → ℕ), Antitone l →
    0 ≤ (p * stripAlternant (weightStaircase t)).coeff (stripExponent (youngShifted l))

theorem SchurPositive.zero : SchurPositive (0 : P t) := by
  intro l hl
  simp

theorem SchurPositive.add {p q : P t} (hp : SchurPositive p) (hq : SchurPositive q) :
    SchurPositive (p + q) := by
  intro l hl
  rw [add_mul, AddMonoidAlgebra.coeff_add]
  exact add_nonneg (hp l hl) (hq l hl)

theorem SchurPositive.sum {A : Type*} (s : Finset A) (p : A → P t)
    (h : ∀ a ∈ s, SchurPositive (p a)) : SchurPositive (∑ a ∈ s, p a) := by
  intro l hl
  rw [sum_mul, coeff_sum]
  exact sum_nonneg (fun i hi => h i hi l hl)

section Orbits

variable {I : Type} [Fintype I] (H : Subgroup (Equiv.Perm I))

abbrev ColouringOrbits (t : ℕ) := OrbitSpace H (PositionColourings I (Fin t))

def orbitContent (q : ColouringOrbits H t) : Fin t → ℕ := colouringContent q.out

omit [Fintype I] in
@[simp] theorem orbitContent_class (c : PositionColourings I (Fin t)) :
    orbitContent H (orbitClass (G := H) c) = colouringContent c := by
  obtain ⟨σ, hσ⟩ := Quotient.exact (Quotient.out_eq (orbitClass (G := H) c))
  funext j
  change colouringContent ((orbitClass (G := H) c).out) j = _
  rw [← hσ]
  exact colouringContent_smul σ.val c j

/-- The weight enumerator of colourings under any position permutation group. -/
def orbitPolynomial (t : ℕ) : P t :=
  ∑ q : ColouringOrbits H t, monomial (stripExponent (orbitContent H q)) 1

private def contentOrbitEquiv (l : Fin t → ℕ) :
    {q : ColouringOrbits H t // orbitContent H q = l} ≃
      OrbitSpace H (ContentColourings I (Fin t) l) :=
  Equiv.subtypeQuotientEquivQuotientSubtype
    (fun c : PositionColourings I (Fin t) => ∀ j, colouringContent c j = l j)
    (fun q : ColouringOrbits H t => orbitContent H q = l)
    (fun c => by
      change (∀ j, colouringContent c j = l j) ↔
        orbitContent H (orbitClass (G := H) c) = l
      rw [orbitContent_class, funext_iff]) (by
      intro x y
      constructor
      · rintro ⟨σ, hσ⟩
        exact ⟨σ, congrArg Subtype.val hσ⟩
      · rintro ⟨σ, hσ⟩
        exact ⟨σ, Subtype.ext hσ⟩)

theorem coeff_orbitPolynomial (l : Fin t → ℕ) :
    (orbitPolynomial H t).coeff (stripExponent l) =
      (Nat.card (OrbitSpace H (ContentColourings I (Fin t) l)) : ℤ) := by
  rw [orbitPolynomial, ← Nat.card_congr (contentOrbitEquiv H l)]
  simp [coeff_monomial, stripExponent_inj, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm]

private theorem orbitPolynomial_isHomogeneous (t : ℕ) :
    (orbitPolynomial H t).IsHomogeneous (Fintype.card I) := by
  unfold orbitPolynomial
  apply IsHomogeneous.sum
  intro q _
  apply isHomogeneous_monomial
  simp only [Finsupp.degree_eq_sum, stripExponent_apply, orbitContent, colouringContent,
    Nat.card_eq_fintype_card]
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv q.out)

private theorem orbitPolynomial_pairing (l : Fin t → ℕ) :
    (((orbitPolynomial H t * stripAlternant (weightStaircase t)).coeff
      (stripExponent (youngShifted l)) : ℤ) : ℂ) =
    characterPairing (inducedTrivial H).ρ.character (jacobiTrudiYoungCharacter I l) := by
  unfold stripAlternant jacobiTrudiYoungCharacter
  rw [characterPairing_sum]
  simp only [mul_sum, coeff_sum, coeff_mul_monomial', Int.cast_sum]
  apply sum_congr rfl
  intro σ _
  rw [characterPairing_inducedTrivial_permutation]
  have hcond : stripExponent (fun i => weightStaircase t (σ i)) ≤ stripExponent (youngShifted l) ↔
      ∀ i, 0 ≤ jacobiTrudiContent l σ i := by
    change (∀ i, stripExponent (fun j => weightStaircase t (σ j)) i ≤
      stripExponent (youngShifted l) i) ↔ _
    simp only [stripExponent_apply]
    constructor
    · intro h i
      have hi := i.isLt
      have hs := (σ i).isLt
      have hh := h i
      dsimp [weightStaircase, youngShifted, jacobiTrudiContent] at *
      omega
    · intro h i
      have hi := i.isLt
      have hs := (σ i).isLt
      have hh := h i
      dsimp [weightStaircase, youngShifted, jacobiTrudiContent] at *
      omega
  have hdiff : stripExponent (youngShifted l) - stripExponent (fun i => weightStaircase t (σ i)) =
      stripExponent (fun i => (jacobiTrudiContent l σ i).toNat) := by
    ext i
    simp only [Finsupp.coe_tsub, Pi.sub_apply, stripExponent_apply]
    have hi := i.isLt
    have hs := (σ i).isLt
    dsimp [weightStaircase, youngShifted, jacobiTrudiContent]
    omega
  simp only [hcond, hdiff, coeff_orbitPolynomial]
  split <;> simp [mul_comm]

theorem orbitPolynomial_schurPositive (t : ℕ) : SchurPositive (orbitPolynomial H t) := by
  intro l hl
  by_cases h : (∑ i, l i) = Fintype.card I
  · obtain ⟨T, hT⟩ := jacobiTrudiYoungCharacter_is_irreducible I t l hl h
    have he := congrArg Complex.re (orbitPolynomial_pairing H l)
    rw [hT, Complex.intCast_re, characterPairing_re_eq_finrank] at he
    exact_mod_cast he.ge.trans' (Nat.cast_nonneg _)
  · have he : (orbitPolynomial H t * stripAlternant (weightStaircase t)).coeff
        (stripExponent (youngShifted l)) = 0 := by
      apply ((orbitPolynomial_isHomogeneous H t).mul (stripAlternant_isHomogeneous _)).coeff_eq_zero
      simp only [Finsupp.degree_eq_sum, stripExponent_apply, youngShifted, sum_add_distrib]
      exact fun e => h (Nat.add_right_cancel e)
    rw [he]

end Orbits

end
end Foulkes.FixedScale.Parts
