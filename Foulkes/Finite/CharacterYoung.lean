import Foulkes.Finite.CharacterOrbit

namespace OAI.Problem346.FiniteCharacter

noncomputable section
open scoped BigOperators Classical
open Representation

/-- Colourings of positions, with the action on positions kept explicit. -/
@[implicit_reducible] def PositionColourings (I C : Type) := I → C

instance {I C : Type} [Fintype I] [Fintype C] : Fintype (PositionColourings I C) :=
  inferInstanceAs (Fintype (I → C))

instance positionColouringAction (I C : Type) :
    MulAction (Equiv.Perm I) (PositionColourings I C) where
  smul σ c := fun i => c (σ.symm i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Number of positions carrying each colour. -/
def colouringContent {I C : Type} (c : PositionColourings I C) (j : C) : ℕ :=
  Nat.card {i : I // c i = j}

theorem colouringContent_smul {I C : Type} (σ : Equiv.Perm I)
    (c : PositionColourings I C) (j : C) : colouringContent (σ • c) j = colouringContent c j := by
  apply Nat.card_congr
  exact Equiv.subtypeEquiv σ.symm (fun _ => Iff.rfl)

/-- Words with prescribed contents: the usual ordered Young permutation set. -/
def ContentColourings (I C : Type) (lam : C → ℕ) :=
  {c : PositionColourings I C // ∀ j, colouringContent c j = lam j}

instance {I C : Type} [Fintype I] [Fintype C] (lam : C → ℕ) :
    Fintype (ContentColourings I C lam) :=
  inferInstanceAs (Fintype {c : PositionColourings I C // ∀ j, colouringContent c j = lam j})

instance contentColouringAction (I C : Type) (lam : C → ℕ) :
    MulAction (Equiv.Perm I) (ContentColourings I C lam) where
  smul σ c := ⟨σ • c.val, fun j => (colouringContent_smul σ c.val j).trans (c.property j)⟩
  one_smul c := by apply Subtype.ext; rfl
  mul_smul σ τ c := by apply Subtype.ext; rfl

/-- The concrete ordered Young permutation representation on words with content lam. -/
abbrev youngPermutationRep (I C : Type) (lam : C → ℕ) :=
  permutationRep (Equiv.Perm I) (ContentColourings I C lam)

/-- Weight/Young pairing for the actual induced rectangular block module. -/
theorem block_young_characterPairing (a b k : ℕ) (lam : Fin k → ℕ) :
    characterPairing (inducedTrivial (gridBlockGroup a b)).ρ.character
      (youngPermutationRep (Fin a × Fin b) (Fin k) lam).character =
      (Nat.card (OrbitSpace (gridBlockGroup a b)
        (ContentColourings (Fin a × Fin b) (Fin k) lam)) : ℂ) :=
  characterPairing_inducedTrivial_permutation (gridBlockGroup a b)

/-- The content occurring in one Jacobi–Trudi determinant term. -/
def jacobiTrudiContent {k : ℕ} (lam : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) (i : Fin k) : ℤ :=
  (lam i : ℤ) - i.val + (σ i).val

/-- The signed Young permutation character in the Jacobi–Trudi formula. -/
def jacobiTrudiYoungCharacter (I : Type) [Fintype I] {k : ℕ} (lam : Fin k → ℕ) :
    Equiv.Perm I → ℂ :=
  fun g => ∑ σ : Equiv.Perm (Fin k),
    (if ∀ i, 0 ≤ jacobiTrudiContent lam σ i then ((σ.sign : ℤ) : ℂ) else 0) *
      (youngPermutationRep I (Fin k) (fun i => (jacobiTrudiContent lam σ i).toNat)).character g

/-- The integer alternant of concrete block-orbit counts. -/
def blockOrbitAlternant (a b : ℕ) {k : ℕ} (lam : Fin k → ℕ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin k),
    if ∀ i, 0 ≤ jacobiTrudiContent lam σ i then
      (σ.sign : ℤ) * Nat.card (OrbitSpace (gridBlockGroup a b)
        (ContentColourings (Fin a × Fin b) (Fin k)
          (fun i => (jacobiTrudiContent lam σ i).toNat)))
    else 0

/-- The signed numerical orbit transform is the scalar product with the actual
virtual Young character; all terms are genuine finite-group trace characters. -/
theorem block_jacobiTrudi_characterPairing (a b k : ℕ) (lam : Fin k → ℕ) :
    characterPairing (inducedTrivial (gridBlockGroup a b)).ρ.character
      (jacobiTrudiYoungCharacter (Fin a × Fin b) lam) = (blockOrbitAlternant a b lam : ℂ) := by
  unfold jacobiTrudiYoungCharacter
  rw [characterPairing_sum]
  simp only [blockOrbitAlternant, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [block_young_characterPairing]
  split <;> simp_all

end
end OAI.Problem346.FiniteCharacter
