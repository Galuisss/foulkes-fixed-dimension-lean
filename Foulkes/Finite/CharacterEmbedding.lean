import Foulkes.Finite.CharacterVirtual

namespace OAI.Problem346.FiniteCharacter
noncomputable section
open scoped BigOperators Classical
open Representation

/-- The number of summands in each fibre of an isomorphism-class label. -/
def fibreMultiplicity {A Q : Type} [Fintype A] (f : A → Q) (q : Q) : ℕ :=
  Fintype.card {a // f a = q}

set_option backward.isDefEq.respectTransparency false in
/-- Regrouping actual irreducible summands gives actual multiplicity-space
equivalences, not only equality of their characters. -/
def piRepMultiplicityEquiv {A Q : Type} [Fintype A] [Fintype Q]
    {W : A → Type} [∀ a, AddCommGroup (W a)] [∀ a, Module ℂ (W a)]
    {U : Q → Type} [∀ q, AddCommGroup (U q)] [∀ q, Module ℂ (U q)]
    {G : Type} [Group G]
    (τ : ∀ a, Representation ℂ G (W a)) (ρ : ∀ q, Representation ℂ G (U q))
    (f : A → Q) (h : ∀ a, Nonempty (Representation.Equiv (τ a) (ρ (f a)))) :
    Representation.Equiv (piRep τ) (multiplicityRep ρ (fibreMultiplicity f)) := by
  let B (q : Q) := {a // f a = q}
  let e (q : Q) : Fin (fibreMultiplicity f q) ≃ B q := (Fintype.equivFin (B q)).symm
  let J := Σ q : Q, Fin (fibreMultiplicity f q)
  let E : J ≃ A := (Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f)
  have hE (p : J) : f (E p) = p.1 := (e p.1 p.2).property
  let T (p : J) : Representation.Equiv (τ (E p)) (ρ p.1) :=
    Classical.choice (by
      have hh := h (E p)
      exact (hE p) ▸ hh)
  let L := (LinearEquiv.piCongrLeft (R := ℂ) (φ := W) E).symm.trans
    ((LinearEquiv.piCongrRight (fun p => (T p).toLinearEquiv)).trans
      (LinearEquiv.piCurry ℂ (fun q (_ : Fin (fibreMultiplicity f q)) => U q)))
  refine Representation.Equiv.mk L ?_
  intro g
  apply LinearMap.ext
  intro x
  funext q j
  change T ⟨q, j⟩ (τ (E ⟨q, j⟩) g (x (E ⟨q, j⟩))) =
    ρ q g (T ⟨q, j⟩ (x (E ⟨q, j⟩)))
  exact LinearMap.congr_fun ((T ⟨q, j⟩).isIntertwining' g) _


/-- Intrinsic finite-group multiplicity-order criterion. All actual decompositions
and all grouping equivalences are constructed in the proof. -/
theorem embedding_iff_irreducible_multiplicities {G A B : Type} [Group G] [Fintype G]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    (ρ : Representation ℂ G A) (σ : Representation ℂ G B) :
    (∃ f : IntertwiningMap ρ σ, Function.Injective f) ↔
      ∀ T : ComplexIrrep G,
        Module.finrank ℂ (IntertwiningMap T.rep ρ) ≤ Module.finrank ℂ (IntertwiningMap T.rep σ) := by
  constructor
  · rintro ⟨f, hf⟩ T
    exact finrank_intertwining_le_of_embedding T.rep f hf
  · intro h
    obtain ⟨m, S, ⟨eρ⟩⟩ := representation_equiv_pi_irreducibles ρ
    obtain ⟨n, T, ⟨eσ⟩⟩ := representation_equiv_pi_irreducibles σ
    let U : Fin m ⊕ Fin n → ComplexIrrep G := Sum.elim S T
    let Q := IrrepFamilyClasses U
    let R := fun q : Q => (irrepClassRepresentative U q).rep
    let fS : Fin m → Q := fun i => Quotient.mk (irrepFamilySetoid U) (Sum.inl i)
    let fT : Fin n → Q := fun i => Quotient.mk (irrepFamilySetoid U) (Sum.inr i)
    have hS (i : Fin m) : Nonempty (Representation.Equiv (S i).rep (R (fS i))) := by
      change Nonempty (Representation.Equiv (U (Sum.inl i)).rep (U (fS i).out).rep)
      exact Quotient.exact (Quotient.out_eq (fS i)).symm
    have hT (i : Fin n) : Nonempty (Representation.Equiv (T i).rep (R (fT i))) := by
      change Nonempty (Representation.Equiv (U (Sum.inr i)).rep (U (fT i).out).rep)
      exact Quotient.exact (Quotient.out_eq (fT i)).symm
    let Eρ := eρ.trans (piRepMultiplicityEquiv (fun i => (S i).rep) R fS hS)
    let Eσ := eσ.trans (piRepMultiplicityEquiv (fun i => (T i).rep) R fT hT)
    have hsep : ∀ q r : Q, Nonempty (Representation.Equiv (R q) (R r)) → q = r :=
      irrepClassRepresentative_separated U
    apply embedding_of_multiplicity_le R Eρ Eσ
    intro q
    rw [← finrank_intertwining_of_decomposition R hsep Eρ q,
      ← finrank_intertwining_of_decomposition R hsep Eσ q]
    exact h (irrepClassRepresentative U q)

/-- The character-pairing multiplicities used in the numerical comparison are
intrinsic dimensions of actual intertwining spaces. -/
theorem characterPairing_re_eq_finrank {G A B : Type} [Group G] [Fintype G]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    (ρ : Representation ℂ G A) (σ : Representation ℂ G B) :
    (characterPairing ρ.character σ.character).re =
      (Module.finrank ℂ (IntertwiningMap ρ σ) : ℝ) := by
  let : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.ne_of_gt (Nat.card_pos (α := G)))
  rw [characterPairing, Representation.card_inv_mul_sum_char_mul_char_eq_finrank, Complex.natCast_re]

/-- Unconditional finite-group embedding criterion in terms of actual character
multiplicities. No supplied representation decomposition occurs in the statement. -/
theorem embedding_iff_characterPairing_le {G A B : Type} [Group G] [Fintype G]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    (ρ : Representation ℂ G A) (σ : Representation ℂ G B) :
    (∃ f : IntertwiningMap ρ σ, Function.Injective f) ↔
      ∀ T : ComplexIrrep G,
        (characterPairing T.rep.character ρ.character).re ≤
          (characterPairing T.rep.character σ.character).re := by
  rw [embedding_iff_irreducible_multiplicities]
  apply forall_congr'
  intro T
  rw [characterPairing_re_eq_finrank, characterPairing_re_eq_finrank]
  exact Nat.cast_le.symm


theorem characterPairing_neg_right {G : Type} [Group G] [Fintype G] (χ ψ : G → ℂ) :
    characterPairing χ (-ψ) = -characterPairing χ ψ := by
  simp [characterPairing, Finset.sum_neg_distrib]

/-- A norm-one virtual test which detects an actual irreducible is that character,
up to sign. -/
theorem virtual_norm_one_detects_irrep {G : Type} [Group G] [Fintype G]
    (T : ComplexIrrep G) (χ : G → ℂ) (hvirtual : IsIntegralVirtualCharacter χ)
    (hnorm : characterPairing χ χ = 1) (hne : characterPairing T.rep.character χ ≠ 0) :
    χ = T.rep.character ∨ χ = -T.rep.character := by
  obtain ⟨S, hS⟩ := integralVirtual_norm_one hvirtual hnorm
  let : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.ne_of_gt (Nat.card_pos (α := G)))
  have horth : characterPairing T.rep.character S.rep.character =
      if Nonempty (Representation.Equiv T.rep S.rep) then 1 else 0 :=
    Representation.char_orthonormal S.rep T.rep
  by_cases he : Nonempty (Representation.Equiv T.rep S.rep)
  · obtain ⟨e⟩ := he
    have hc := Representation.char_iso e
    rcases hS with hS | hS
    · exact Or.inl (hS.trans hc.symm)
    · exact Or.inr (hS.trans (congrArg Neg.neg hc.symm))
  · simp only [he, ite_false] at horth
    rcases hS with hS | hS
    · exact False.elim (hne (hS ▸ horth))
    · apply False.elim
      apply hne
      rw [hS, characterPairing_neg_right, horth, neg_zero]

/-- Finite virtual tests suffice when they detect every constituent of the source.
Nonnegative source coefficients choose their signs; coefficient domination then
constructs a genuine equivariant injection. -/
theorem embedding_of_virtual_character_detection {G A B J : Type} [Group G] [Fintype G]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    (ρ : Representation ℂ G A) (σ : Representation ℂ G B) (χ : J → G → ℂ)
    (hvirtual : ∀ j, IsIntegralVirtualCharacter (χ j))
    (hnorm : ∀ j, characterPairing (χ j) (χ j) = 1)
    (hdetect : ∀ T : ComplexIrrep G, 0 < Module.finrank ℂ (IntertwiningMap T.rep ρ) →
      ∃ j, characterPairing T.rep.character (χ j) ≠ 0)
    (hnonneg : ∀ j, 0 ≤ (characterPairing ρ.character (χ j)).re)
    (hle : ∀ j, (characterPairing ρ.character (χ j)).re ≤
      (characterPairing σ.character (χ j)).re) :
    ∃ f : IntertwiningMap ρ σ, Function.Injective f := by
  apply (embedding_iff_characterPairing_le ρ σ).mpr
  intro T
  by_cases hz : Module.finrank ℂ (IntertwiningMap T.rep ρ) = 0
  · rw [characterPairing_re_eq_finrank, hz, Nat.cast_zero, characterPairing_re_eq_finrank]
    positivity
  · have hs : 0 < Module.finrank ℂ (IntertwiningMap T.rep ρ) := Nat.pos_of_ne_zero hz
    obtain ⟨j, hj⟩ := hdetect T hs
    obtain he | he := virtual_norm_one_detects_irrep T (χ j) (hvirtual j) (hnorm j) hj
    · simpa only [he, characterPairing_comm ρ.character T.rep.character,
        characterPairing_comm σ.character T.rep.character] using hle j
    · have hneg : 0 ≤ -(characterPairing T.rep.character ρ.character).re := by
        simpa only [he, characterPairing_neg_right, Complex.neg_re,
          characterPairing_comm ρ.character T.rep.character] using hnonneg j
      have hpos : 0 < (characterPairing T.rep.character ρ.character).re := by
        rw [characterPairing_re_eq_finrank]
        exact_mod_cast hs
      linarith

end
end OAI.Problem346.FiniteCharacter
