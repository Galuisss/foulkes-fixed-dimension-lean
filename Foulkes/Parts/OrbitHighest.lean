import Foulkes.Parts.RepresentationWeights
import Foulkes.Highest.Space
import Foulkes.Parts.TriangularAction

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest Representation

noncomputable section

variable {I : Type} [Fintype I] {t : ℕ}

theorem orbitPolynomial_eq_inducedWeight (H : Subgroup (Equiv.Perm I)) (t : ℕ) :
    orbitPolynomial H t = representationWeight (MonoidHom.id _) (inducedTrivial H).ρ t := by
  ext e
  let m : Fin t → ℕ := fun i => e i
  have he : stripExponent m = e := by ext i; rfl
  rw [← he, coeff_orbitPolynomial, coeff_representationWeight]
  have h := congrArg Complex.re (characterPairing_inducedTrivial_permutation
    H (X := ContentColourings I (Fin t) m))
  rw [characterPairing_re_eq_finrank, Complex.natCast_re] at h
  exact_mod_cast h.symm

/-- Highest words fixed by an arbitrary position permutation subgroup. -/
abbrev subgroupHighest (H : Subgroup (Equiv.Perm I)) (l : Fin t → ℕ) :
    @Submodule ℂ ↥(space I l).toSubmodule _ AddCommGroup.toAddCommMonoid _ :=
  Representation.invariants (k := ℂ) (G := ↥H) (V := ↥(space I l).toSubmodule) ((S I l).comp H.subtype)

instance subgroupHighest_addCommGroup (H : Subgroup (Equiv.Perm I)) (l : Fin t → ℕ) :
    AddCommGroup ↥(subgroupHighest H l) := @Submodule.addCommGroup ℂ ↥(space I l).toSubmodule _ _ _ (subgroupHighest H l)

private theorem coeff_orbitPolynomial_eq_finrank_highestHom (H : Subgroup (Equiv.Perm I))
    (l : Fin t → ℕ) (hl : Antitone l) (hs : (∑ j, l j) = Fintype.card I) :
    (orbitPolynomial H t * stripAlternant (weightStaircase t)).coeff (stripExponent (youngShifted l)) =
      Module.finrank ℂ (IntertwiningMap (inducedTrivial H).ρ (S I l)) := by
  obtain ⟨T,hT⟩ := jacobiTrudiYoungCharacter_is_irreducible I t l hl hs
  obtain ⟨f,hf⟩ := embeds_in_space l hl hs T hT
  obtain ⟨g,hg⟩ := embeds_from_space l T hT
  have hc := same_character (W := ↥(space I l).toSubmodule) T.rep (S I l) f hf g hg
  rw [orbitPolynomial_eq_inducedWeight]
  let p := representationWeight (MonoidHom.id _) (inducedTrivial H).ρ t * stripAlternant (weightStaircase t)
  have hpair : (p.coeff (stripExponent (youngShifted l)) : ℂ) =
      characterPairing (inducedTrivial H).ρ.character (jacobiTrudiYoungCharacter I l) :=
    representationWeight_pairing (MonoidHom.id _) (inducedTrivial H).ρ l
  have hpair' := hpair.trans (congrArg (characterPairing (inducedTrivial H).ρ.character) (hT.trans hc))
  have h := congrArg Complex.re hpair'
  rw [Complex.intCast_re, characterPairing_re_eq_finrank] at h
  apply Int.cast_injective (α := ℝ)
  simpa only [Int.cast_natCast] using h

/-- The Weyl coefficient of the orbit enumerator is the dimension of the
actual highest subspace fixed by the position subgroup. -/
theorem coeff_orbitPolynomial_eq_finrank_highest (H : Subgroup (Equiv.Perm I))
    (l : Fin t → ℕ) (hl : Antitone l) (hs : (∑ j, l j) = Fintype.card I) :
    (orbitPolynomial H t * stripAlternant (weightStaircase t)).coeff (stripExponent (youngShifted l)) =
      Module.finrank ℂ ↥(subgroupHighest H l) := by
  rw [coeff_orbitPolynomial_eq_finrank_highestHom H l hl hs,
    (inducedTrivialHomInvariantsEquiv (T := ↥(space I l).toSubmodule) H (S I l)).finrank_eq]

theorem coeff_orbitPolynomial_eq_finrank_highest_any (H : Subgroup (Equiv.Perm I))
    (l : Fin t → ℕ) (hl : Antitone l) :
    (orbitPolynomial H t * stripAlternant (weightStaircase t)).coeff (stripExponent (youngShifted l)) =
      Module.finrank ℂ ↥(subgroupHighest H l) := by
  by_cases h : (∑ j, l j) = Fintype.card I
  · exact coeff_orbitPolynomial_eq_finrank_highest H l hl h
  · have : IsEmpty (ContentColourings I (Fin t) l) := ⟨fun w =>
      h ((congrArg (fun c : Fin t → ℕ => ∑ j, c j) (funext w.property).symm).trans
        (colouringContent_total w.val))⟩
    have : Subsingleton ↥(subgroupHighest H l) := inferInstance
    rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, orbitPolynomial_eq_inducedWeight]
    apply ((representationWeight_homogeneous _ _).mul (stripAlternant_isHomogeneous _)).coeff_eq_zero
    simp only [Finsupp.degree_eq_sum, stripExponent_apply, youngShifted, sum_add_distrib]
    exact fun he => h (Nat.add_right_cancel he)

end
end Foulkes.FixedScale.Parts
