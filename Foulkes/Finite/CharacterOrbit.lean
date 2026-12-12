import Foulkes.Finite.RepresentationExact

namespace OAI.Problem346.FiniteCharacter

noncomputable section
open scoped BigOperators Classical
open Representation

variable {G X : Type*} [Group G] [MulAction G X]

/-- The genuine complex permutation representation on the basis indexed by a G-set. -/
def permutationRep (G X : Type*) [Group G] [MulAction G X] :
    Representation ℂ G (X →₀ ℂ) where
  toFun g := Finsupp.lmapDomain ℂ ℂ (g • ·)
  map_one' := by
    apply Finsupp.lhom_ext'
    intro x
    apply LinearMap.ext
    intro c
    simp [Finsupp.lmapDomain_apply]
  map_mul' g h := by
    apply Finsupp.lhom_ext'
    intro x
    apply LinearMap.ext
    intro c
    simp [Finsupp.lmapDomain_apply, mul_smul]

@[simp] theorem permutationRep_single (g : G) (x : X) (c : ℂ) :
    permutationRep G X g (Finsupp.single x c) = Finsupp.single (g • x) c := by
  simp [permutationRep, Finsupp.lmapDomain_apply]

/-- The trace character of a permutation module counts its fixed basis vectors. -/
theorem permutationRep_character [Fintype X] (g : G) :
    (permutationRep G X).character g = (Nat.card {x : X // g • x = x} : ℂ) := by
  classical
  rw [Nat.card_eq_fintype_card, Representation.character,
    LinearMap.trace_eq_matrix_trace ℂ (Finsupp.basisSingleOne (R := ℂ))]
  simp [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    Finsupp.coe_basisSingleOne, Finsupp.single_apply, Fintype.card_subtype, eq_comm]

abbrev OrbitSpace (G X : Type*) [Group G] [MulAction G X] :=
  Quotient (MulAction.orbitRel G X)

def orbitClass (x : X) : OrbitSpace G X := Quotient.mk _ x

@[simp] theorem orbitClass_smul (g : G) (x : X) : orbitClass (g • x) = orbitClass (G := G) x :=
  Quotient.sound ⟨g, rfl⟩

/-- Quotient the basis by its actual group orbits. -/
def orbitProjection : (X →₀ ℂ) →ₗ[ℂ] OrbitSpace G X →₀ ℂ :=
  Finsupp.lmapDomain ℂ ℂ (orbitClass (G := G))

@[simp] theorem orbitProjection_single (x : X) (c : ℂ) :
    orbitProjection (G := G) (Finsupp.single x c) = Finsupp.single (orbitClass x) c := by
  simp [orbitProjection, Finsupp.lmapDomain_apply]

def permutationCoinvariantsToOrbits :
    Coinvariants (permutationRep G X) →ₗ[ℂ] OrbitSpace G X →₀ ℂ :=
  Coinvariants.lift _ orbitProjection (fun g => by
    apply Finsupp.lhom_ext'
    intro x
    apply LinearMap.ext
    intro c
    simp)

private def orbitCoinvariantBasis (q : OrbitSpace G X) : Coinvariants (permutationRep G X) :=
  Quotient.liftOn q (fun x => Coinvariants.mk _ (Finsupp.single x 1)) (by
    intro x y h
    obtain ⟨g, hg⟩ := h
    rw [← hg]
    simpa only [permutationRep_single] using
      Coinvariants.mk_self_apply (permutationRep G X) g (Finsupp.single y 1))

def orbitsToPermutationCoinvariants :
    (OrbitSpace G X →₀ ℂ) →ₗ[ℂ] Coinvariants (permutationRep G X) :=
  Finsupp.linearCombination ℂ orbitCoinvariantBasis

@[simp] theorem orbitsToPermutationCoinvariants_single (x : X) (c : ℂ) :
    orbitsToPermutationCoinvariants (G := G) (Finsupp.single (orbitClass x) c) =
      Coinvariants.mk _ (Finsupp.single x c) := by
  simp only [orbitsToPermutationCoinvariants, Finsupp.linearCombination_single]
  change c • Coinvariants.mk (permutationRep G X) (Finsupp.single x 1) = _
  rw [← map_smul]
  congr 1
  simp [Finsupp.smul_single]

/-- Actual coinvariants of a permutation module have the group orbits as a basis. -/
def permutationCoinvariantsOrbitEquiv :
    Coinvariants (permutationRep G X) ≃ₗ[ℂ] (OrbitSpace G X →₀ ℂ) :=
  LinearEquiv.ofLinearMap permutationCoinvariantsToOrbits orbitsToPermutationCoinvariants (by
    apply Finsupp.lhom_ext'
    intro q
    induction q using Quotient.inductionOn with | h x =>
      apply LinearMap.ext
      intro c
      change permutationCoinvariantsToOrbits
        (orbitsToPermutationCoinvariants (G := G) (Finsupp.single (orbitClass x) c)) = _
      rw [orbitsToPermutationCoinvariants_single]
      exact orbitProjection_single x c) (by
    apply Coinvariants.hom_ext
    apply Finsupp.lhom_ext'
    intro x
    apply LinearMap.ext
    intro c
    simp [permutationCoinvariantsToOrbits])


/-- The dimension of the quotient representation is the actual orbit count. -/
theorem finrank_permutationCoinvariants [Fintype X] :
    Module.finrank ℂ (Coinvariants (permutationRep G X)) = Nat.card (OrbitSpace G X) := by
  rw [(permutationCoinvariantsOrbitEquiv (G := G) (X := X)).finrank_eq]
  rw [Module.finrank_finsupp_self, Fintype.card_eq_nat_card]

theorem permutationRep_character_inv [Fintype X] (g : G) :
    (permutationRep G X).character g⁻¹ = (permutationRep G X).character g := by
  rw [permutationRep_character, permutationRep_character]
  congr 1
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight (fun x => ?_)
  constructor
  · intro h
    have hh := congrArg (g • ·) h
    simpa only [smul_smul, mul_inv_cancel, one_smul] using hh.symm
  · intro h
    have hh := congrArg (g⁻¹ • ·) h
    simpa only [smul_smul, inv_mul_cancel, one_smul] using hh.symm

/-- Fixed pairs are pairs of fixed points. -/
def fixedPairEquiv {Y : Type*} [MulAction G Y] (g : G) :
    {p : X × Y // g • p = p} ≃ ({x : X // g • x = x} × {y : Y // g • y = y}) where
  toFun p := (⟨p.val.1, congrArg Prod.fst p.property⟩,
    ⟨p.val.2, congrArg Prod.snd p.property⟩)
  invFun p := ⟨(p.1.val, p.2.val), Prod.ext p.1.property p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem permutationRep_product_character {Y : Type*} [MulAction G Y]
    [Fintype X] [Fintype Y] (g : G) :
    (permutationRep G (X × Y)).character g =
      (permutationRep G X).character g * (permutationRep G Y).character g := by
  simp only [permutationRep_character]
  rw [Nat.card_congr (fixedPairEquiv (X := X) (Y := Y) g), Nat.card_prod, Nat.cast_mul]

/-- Burnside turns the actual permutation-character scalar product into an orbit
count on the diagonal product action. -/
theorem characterPairing_permutation [Fintype G] {Y : Type*} [MulAction G Y]
    [Fintype X] [Fintype Y] :
    characterPairing (permutationRep G X).character (permutationRep G Y).character =
      (Nat.card (OrbitSpace G (X × Y)) : ℂ) := by
  have hprod (g : G) :
      (permutationRep G Y).character g * (permutationRep G X).character g⁻¹ =
        (permutationRep G (X × Y)).character g := by
    rw [permutationRep_character_inv, permutationRep_product_character, mul_comm]
  unfold characterPairing
  simp_rw [hprod, permutationRep_character]
  rw [← Nat.cast_sum]
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (X × Y)
  have hburn' : (∑ g : G, Nat.card {p : X × Y // g • p = p}) =
      Nat.card (OrbitSpace G (X × Y)) * Nat.card G := by
    change (∑ g : G, Nat.card (MulAction.fixedBy (X × Y) g)) = _
    simpa only [Nat.card_eq_fintype_card] using hburn
  rw [hburn', Nat.cast_mul]
  have hg : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.card_pos (α := G))
  field_simp

/-- Equivariant maps between two genuine permutation modules count the diagonal
orbits, hence double cosets when the two G-sets are coset spaces. -/
theorem finrank_intertwining_permutation [Fintype G] {Y : Type*} [MulAction G Y]
    [Fintype X] [Fintype Y] :
    Module.finrank ℂ (IntertwiningMap (permutationRep G X) (permutationRep G Y)) =
      Nat.card (OrbitSpace G (X × Y)) := by
  let : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.ne_of_gt (Nat.card_pos (α := G)))
  apply Nat.cast_injective (R := ℂ)
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  exact characterPairing_permutation


/-- A map from the one-dimensional trivial representation is its invariant value at 1. -/
def trivialHomInvariantsEquiv {G T : Type*} [Group G]
    [AddCommGroup T] [Module ℂ T] (π : Representation ℂ G T) :
    IntertwiningMap (Representation.trivial ℂ G ℂ) π ≃ₗ[ℂ] π.invariants where
  toFun f := ⟨f 1, fun g => (LinearMap.congr_fun (f.isIntertwining' g) 1).symm⟩
  invFun t := ⟨LinearMap.toSpanSingleton ℂ T t.val, fun g => by
    apply LinearMap.ext
    intro c
    change c • t.val = π g (c • t.val)
    rw [map_smul, t.property g]⟩
  left_inv f := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro c
    change c • f 1 = f c
    simpa using (f.map_smul c 1).symm
  right_inv t := by apply Subtype.ext; simp [LinearMap.toSpanSingleton]
  map_add' f g := rfl
  map_smul' c f := rfl

/-- Concrete linear Frobenius reciprocity for an induced trivial module. -/
def inducedTrivialHomInvariantsEquiv {G T : Type} [Group G]
    [AddCommGroup T] [Module ℂ T] (H : Subgroup G) (π : Representation ℂ G T) :
    IntertwiningMap (inducedTrivial H).ρ π ≃ₗ[ℂ] Representation.invariants (π.comp H.subtype) :=
  (Rep.homLinearEquiv (inducedTrivial H) (Rep.of π)).symm.trans
    ((Rep.indResHomEquiv H.subtype (Rep.trivial ℂ H ℂ) (Rep.of π)).trans
      ((Rep.homLinearEquiv (Rep.trivial ℂ H ℂ) (Rep.res H.subtype (Rep.of π))).trans
        (trivialHomInvariantsEquiv (π.comp H.subtype))))

/-- Invariant vectors in a permutation representation are counted by its orbits. -/
theorem finrank_permutationInvariants [Fintype G] [Fintype X] :
    Module.finrank ℂ (permutationRep G X).invariants = Nat.card (OrbitSpace G X) := by
  let : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.ne_of_gt (Nat.card_pos (α := G)))
  apply Nat.cast_injective (R := ℂ)
  rw [← Representation.card_inv_mul_sum_char_eq_finrank]
  simp_rw [permutationRep_character]
  rw [← Nat.cast_sum]
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have hburn' : (∑ g : G, Nat.card {x : X // g • x = x}) =
      Nat.card (OrbitSpace G X) * Nat.card G := by
    change (∑ g : G, Nat.card (MulAction.fixedBy X g)) = _
    simpa only [Nat.card_eq_fintype_card] using hburn
  rw [hburn', Nat.cast_mul]
  have hg : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.card_pos (α := G))
  field_simp

/-- The actual Hom multiplicity of an induced block module against any finite
permutation representation counts the block-group orbits of its basis set. -/
theorem finrank_inducedTrivial_permutation {G X : Type} [Group G] [MulAction G X]
    [Fintype G] [Fintype X] (H : Subgroup G) :
    Module.finrank ℂ (IntertwiningMap (inducedTrivial H).ρ (permutationRep G X)) =
      Nat.card (OrbitSpace H X) := by
  rw [(inducedTrivialHomInvariantsEquiv H (permutationRep G X)).finrank_eq]
  change Module.finrank ℂ (permutationRep H X).invariants = _
  exact finrank_permutationInvariants

/-- The same orbit number is the normalized scalar product of the actual trace
characters, with no character-model hypothesis. -/
theorem characterPairing_inducedTrivial_permutation {G X : Type} [Group G] [MulAction G X]
    [Fintype G] [Fintype X] (H : Subgroup G) :
    characterPairing (inducedTrivial H).ρ.character (permutationRep G X).character =
      (Nat.card (OrbitSpace H X) : ℂ) := by
  let : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Nat.ne_of_gt (Nat.card_pos (α := G)))
  rw [characterPairing, Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  rw [finrank_inducedTrivial_permutation]

end
end OAI.Problem346.FiniteCharacter
