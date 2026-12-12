import Foulkes.Parts.OrbitHighest

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Representation Foulkes.Finite OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {I G V : Type} [Fintype I] [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {t : ℕ}

/-- The Weyl coefficient of an equivariant weight enumerator is the dimension
of its multiplicity space in the restricted highest words. -/
theorem coeff_representationWeight_eq_finrank_highestHom
    (γ : G →* Equiv.Perm I) (ρ : Representation ℂ G V) (l : Fin t → ℕ) (hl : Antitone l) :
    (representationWeight γ ρ t * stripAlternant (weightStaircase t)).coeff
        (stripExponent (youngShifted l)) =
      Module.finrank ℂ (IntertwiningMap ρ ((S I l).comp γ)) := by
  by_cases hs : (∑ j, l j) = Fintype.card I
  · obtain ⟨T,hT⟩ := jacobiTrudiYoungCharacter_is_irreducible I t l hl hs
    obtain ⟨f,hf⟩ := embeds_in_space l hl hs T hT
    obtain ⟨g,hg⟩ := embeds_from_space l T hT
    have hChar := hT.trans (same_character (W := ↥(space I l).toSubmodule) T.rep (S I l) f hf g hg)
    have he := representationWeight_pairing γ ρ l
    let ρs : Representation ℂ G ↥(space I l).toSubmodule := (S I l).comp γ
    have hr : (fun g => jacobiTrudiYoungCharacter I l (γ g)) =
        Representation.character (V := ↥(space I l).toSubmodule) ρs := by
      funext g
      exact congrFun hChar (γ g)
    rw [hr] at he
    have hh := congrArg Complex.re he
    rw [Complex.intCast_re,characterPairing_re_eq_finrank] at hh
    exact_mod_cast hh
  · have : IsEmpty (ContentColourings I (Fin t) l) := ⟨fun w =>
      hs ((congrArg (fun c : Fin t → ℕ => ∑ j, c j) (funext w.property).symm).trans
        (colouringContent_total w.val))⟩
    have : Subsingleton ↥(space I l).toSubmodule := inferInstance
    let _ : Subsingleton (IntertwiningMap ρ ((S I l).comp γ)) :=
      ⟨fun f g => DFunLike.ext f g (fun _ => Subsingleton.elim _ _)⟩
    rw [Module.finrank_zero_of_subsingleton,Nat.cast_zero]
    apply ((representationWeight_homogeneous _ _).mul (stripAlternant_isHomogeneous _)).coeff_eq_zero
    simp only [Finsupp.degree_eq_sum,stripExponent_apply,youngShifted,sum_add_distrib]
    exact fun he => hs (Nat.add_right_cancel he)

end
end Foulkes.FixedScale.Parts
