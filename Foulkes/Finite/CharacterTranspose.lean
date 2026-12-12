import Foulkes.Finite.CharacterWeights
import Foulkes.Finite.CharacterEmbedding

namespace OAI.Problem346.FiniteCharacter
noncomputable section
open scoped BigOperators Classical
open Representation

/-- Frobenius reciprocity along any position-group homomorphism. -/
def inducedHomInvariantsEquiv {H G T : Type} [Group H] [Group G]
    [AddCommGroup T] [Module ℂ T] (φ : H →* G) (π : Representation ℂ G T) :
    IntertwiningMap (Rep.ind φ (Rep.trivial ℂ H ℂ)).ρ π ≃ₗ[ℂ]
      Representation.invariants (π.comp φ) :=
  (Rep.homLinearEquiv (Rep.ind φ (Rep.trivial ℂ H ℂ)) (Rep.of π)).symm.trans
    ((Rep.indResHomEquiv φ (Rep.trivial ℂ H ℂ) (Rep.of π)).trans
      ((Rep.homLinearEquiv (Rep.trivial ℂ H ℂ) (Rep.res φ (Rep.of π))).trans
        (trivialHomInvariantsEquiv (π.comp φ))))

/-- Equivalence of representations restricts to an equivalence of fixed subspaces. -/
def invariantsLinearEquiv {G A B : Type} [Group G]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {ρ : Representation ℂ G A} {σ : Representation ℂ G B} (e : Representation.Equiv ρ σ) :
    ρ.invariants ≃ₗ[ℂ] σ.invariants where
  toFun x := ⟨e x.val, fun g => by
    exact (LinearMap.congr_fun (e.isIntertwining' g) x.val).symm.trans
      (congrArg e (x.property g))⟩
  invFun y := ⟨e.symm y.val, fun g => by
    exact (LinearMap.congr_fun (e.symm.isIntertwining' g) y.val).symm.trans
      (congrArg e.symm (y.property g))⟩
  map_add' _ _ := Subtype.ext (map_add e _ _)
  map_smul' _ _ := Subtype.ext (map_smul e _ _)
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

/-- Transposing positions preserves the content of words. -/
def transposeContentEquiv (a b n : ℕ) (lam : Fin n → ℕ) :
    ContentColourings (Fin a × Fin b) (Fin n) lam ≃
      ContentColourings (Fin b × Fin a) (Fin n) lam where
  toFun c := ⟨fun p => c.val (p.2, p.1), fun j => by
    rw [← c.property j]
    exact Nat.card_congr ((Equiv.prodComm (Fin b) (Fin a)).subtypeEquiv (fun _ => Iff.rfl))⟩
  invFun c := ⟨fun p => c.val (p.2, p.1), fun j => by
    rw [← c.property j]
    exact Nat.card_congr ((Equiv.prodComm (Fin a) (Fin b)).subtypeEquiv (fun _ => Iff.rfl))⟩
  left_inv c := Subtype.ext (funext fun _ => rfl)
  right_inv c := Subtype.ext (funext fun _ => rfl)

theorem transposeContentEquiv_action (a b n : ℕ) (lam : Fin n → ℕ)
    (g : gridBlockGroup b a) (c : ContentColourings (Fin a × Fin b) (Fin n) lam) :
    transposeContentEquiv a b n lam (transposedBlockHom a b g • c) =
      g • transposeContentEquiv a b n lam c := by
  apply Subtype.ext
  funext p
  rfl

/-- The transposed restricted Young module is the ordinary Young module on the
transposed grid, as actual representations of the same block group. -/
def transposeYoungRepresentationEquiv (a b n : ℕ) (lam : Fin n → ℕ) :
    Representation.Equiv
      ((youngPermutationRep (Fin a × Fin b) (Fin n) lam).comp (transposedBlockHom a b))
      (permutationRep (gridBlockGroup b a) (ContentColourings (Fin b × Fin a) (Fin n) lam)) :=
  Representation.Equiv.mk
    (Finsupp.lcongr (transposeContentEquiv a b n lam) (LinearEquiv.refl ℂ ℂ)) (by
      intro g
      apply Finsupp.lhom_ext'
      intro c
      apply LinearMap.ext
      intro z
      change (Finsupp.lcongr (transposeContentEquiv a b n lam) (LinearEquiv.refl ℂ ℂ))
        (permutationRep _ _ (transposedBlockHom a b g) (Finsupp.single c z)) =
        permutationRep _ _ g
          ((Finsupp.lcongr (transposeContentEquiv a b n lam) (LinearEquiv.refl ℂ ℂ))
            (Finsupp.single c z))
      simp only [permutationRep_single, Finsupp.lcongr_single, LinearEquiv.refl_apply,
        transposeContentEquiv_action])

/-- The genuine transposed block/Young character pairing is the opposite-grid
orbit count, with both modules placed on the original common symmetric group. -/
theorem transposed_block_young_characterPairing (a b n : ℕ) (lam : Fin n → ℕ) :
    characterPairing (transposedBlockModule a b).ρ.character
      (youngPermutationRep (Fin a × Fin b) (Fin n) lam).character =
      (Nat.card (OrbitSpace (gridBlockGroup b a)
        (ContentColourings (Fin b × Fin a) (Fin n) lam)) : ℂ) := by
  let : Invertible (Nat.card (Equiv.Perm (Fin a × Fin b)) : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.ne_of_gt (Nat.card_pos (α := Equiv.Perm (Fin a × Fin b))))
  rw [characterPairing, Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  rw [(inducedHomInvariantsEquiv (transposedBlockHom a b)
    (youngPermutationRep (Fin a × Fin b) (Fin n) lam)).finrank_eq]
  rw [(invariantsLinearEquiv (transposeYoungRepresentationEquiv a b n lam)).finrank_eq,
    finrank_permutationInvariants]

theorem transposed_block_jacobiTrudi_characterPairing (a b n : ℕ) (lam : Fin n → ℕ) :
    characterPairing (transposedBlockModule a b).ρ.character
      (jacobiTrudiYoungCharacter (Fin a × Fin b) lam) = (blockOrbitAlternant b a lam : ℂ) := by
  unfold jacobiTrudiYoungCharacter
  rw [characterPairing_sum]
  simp only [blockOrbitAlternant, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [transposed_block_young_characterPairing]
  split <;> simp_all

/-- The opposite-side computed coefficient also has the exact actual character meaning. -/
theorem alternantCoefficient_eq_transposed_actual_characterPairing (a b n : ℕ) (lam : Fin n → ℕ) :
    (Foulkes.Finite.alternantCoefficient n a b
      (fun i => lam i + Foulkes.Finite.weightStaircase n i) : ℂ) =
    characterPairing (transposedBlockModule a b).ρ.character
      (jacobiTrudiYoungCharacter (Fin a × Fin b) lam) := by
  rw [alternantCoefficient_eq_blockOrbitAlternant, transposed_block_jacobiTrudi_characterPairing]


universe u

/-- End-to-end reduction from the true checked alternating coefficients to the
original GL-equivariant embedding. The representation tests require only norm one
and detection of the source support. -/
theorem glEmbedding_of_alternant_comparison {J : Type} (a b n : ℕ) (lam : J → Fin n → ℕ)
    (hnorm : ∀ j, characterPairing (jacobiTrudiYoungCharacter (Fin a × Fin b) (lam j))
      (jacobiTrudiYoungCharacter (Fin a × Fin b) (lam j)) = 1)
    (hdetect : ∀ T : ComplexIrrep (Equiv.Perm (Fin a × Fin b)),
      0 < Module.finrank ℂ (IntertwiningMap T.rep (inducedTrivial (gridBlockGroup a b)).ρ) →
      ∃ j, characterPairing T.rep.character (jacobiTrudiYoungCharacter (Fin a × Fin b) (lam j)) ≠ 0)
    (hnonneg : ∀ j, 0 ≤ Foulkes.Finite.alternantCoefficient n b a
      (fun i => lam j i + Foulkes.Finite.weightStaircase n i))
    (hle : ∀ j, Foulkes.Finite.alternantCoefficient n b a
      (fun i => lam j i + Foulkes.Finite.weightStaircase n i) ≤
      Foulkes.Finite.alternantCoefficient n a b
        (fun i => lam j i + Foulkes.Finite.weightStaircase n i))
    (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ L : SymPow a (SymPow b V) →ₗ[ℂ] SymPow b (SymPow a V),
      IsGLEquivariantEmbedding a b V L := by
  let χ := fun j => jacobiTrudiYoungCharacter (Fin a × Fin b) (lam j)
  have hsource (j : J) :
      (characterPairing (inducedTrivial (gridBlockGroup a b)).ρ.character (χ j)).re =
        (Foulkes.Finite.alternantCoefficient n b a
          (fun i => lam j i + Foulkes.Finite.weightStaircase n i) : ℝ) := by
    rw [← alternantCoefficient_eq_actual_characterPairing a b n (lam j)]
    simp
  have htarget (j : J) :
      (characterPairing (transposedBlockModule a b).ρ.character (χ j)).re =
        (Foulkes.Finite.alternantCoefficient n a b
          (fun i => lam j i + Foulkes.Finite.weightStaircase n i) : ℝ) := by
    rw [← alternantCoefficient_eq_transposed_actual_characterPairing a b n (lam j)]
    simp
  obtain ⟨f, hf⟩ := embedding_of_virtual_character_detection
    (inducedTrivial (gridBlockGroup a b)).ρ (transposedBlockModule a b).ρ χ
    (fun j => jacobiTrudiYoungCharacter_isIntegralVirtual _ _) hnorm hdetect
    (fun j => by rw [hsource]; exact_mod_cast hnonneg j)
    (fun j => by rw [hsource, htarget]; exact_mod_cast hle j)
  exact exists_glEmbedding_of_block_module_embedding a b f hf V


end
end OAI.Problem346.FiniteCharacter
