import Foulkes.Parts.OrbitProduct

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite OAI.Problem346.FiniteCharacter

noncomputable section

variable {A : Type} {I : A → Type} (H : ∀ a, Subgroup (Equiv.Perm (I a))) {t : ℕ}

/-- Independent position groups act on the disjoint union of their position sets. -/
def sigmaPositionAction : (∀ a, H a) →* Equiv.Perm (Σ a, I a) :=
  (Equiv.Perm.sigmaCongrRightHom I).comp
    { toFun := fun g a => (g a).val
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

def sigmaPositionGroup : Subgroup (Equiv.Perm (Σ a, I a)) := (sigmaPositionAction H).range

private theorem sigmaGroup_orbit_iff (c d : PositionColourings (Σ a, I a) (Fin t)) :
    MulAction.orbitRel (sigmaPositionGroup H) _ c d ↔
      ∀ a, MulAction.orbitRel (H a) (PositionColourings (I a) (Fin t))
        (fun p => c ⟨a,p⟩) (fun p => d ⟨a,p⟩) := by
  constructor
  · rintro ⟨⟨g,⟨f,rfl⟩⟩,hg⟩ a
    refine ⟨f a, funext fun p => ?_⟩
    exact congrFun hg ⟨a,p⟩
  · intro h
    choose g hg using h
    refine ⟨⟨sigmaPositionAction H g,⟨g,rfl⟩⟩,funext fun p => ?_⟩
    exact congrFun (hg p.1) p.2

def sigmaOrbitEquiv (t : ℕ) : ColouringOrbits (sigmaPositionGroup H) t ≃ (∀ a, ColouringOrbits (H a) t) :=
  Equiv.ofBijective (Quotient.lift (fun c a => orbitClass (G := H a)
    (show PositionColourings (I a) (Fin t) from fun p => c ⟨a,p⟩))
    (fun c d h => funext fun a => Quotient.sound ((sigmaGroup_orbit_iff H c d).1 h a))) (by
      constructor
      · intro x y
        induction x using Quotient.inductionOn with
        | _ c =>
          induction y using Quotient.inductionOn with
          | _ d =>
            intro h
            exact Quotient.sound ((sigmaGroup_orbit_iff H c d).2 fun a =>
              Quotient.exact (congrFun h a))
      · intro q
        refine ⟨orbitClass (G := sigmaPositionGroup H)
          (show PositionColourings (Σ a, I a) (Fin t) from fun p => (q p.1).out p.2), funext fun a => ?_⟩
        exact Quotient.out_eq (q a))

variable [Fintype A] [∀ a, Fintype (I a)]

theorem colouringContent_sigma_sum (c : PositionColourings (Σ a, I a) (Fin t)) (i : Fin t) :
    colouringContent c i =
      ∑ a, colouringContent (show PositionColourings (I a) (Fin t) from fun p => c ⟨a,p⟩) i := by
  let E : {p : Σ a, I a // c p = i} ≃ (Σ a, {p : I a // c ⟨a,p⟩ = i}) :=
    { toFun := fun p => ⟨p.val.1,⟨p.val.2,p.property⟩⟩
      invFun := fun p => ⟨⟨p.1,p.2.val⟩,p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [colouringContent, Nat.card_congr E, Nat.card_sigma]
  rfl

theorem orbitContent_sigma_sum (q : ColouringOrbits (sigmaPositionGroup H) t) :
    orbitContent (sigmaPositionGroup H) q =
      ∑ a, orbitContent (H a) (sigmaOrbitEquiv H t q a) := by
  induction q using Quotient.inductionOn with
  | _ c =>
    change orbitContent (sigmaPositionGroup H) (orbitClass (G := sigmaPositionGroup H) c) =
      ∑ a, orbitContent (H a) (orbitClass (G := H a)
        (show PositionColourings (I a) (Fin t) from fun p => c ⟨a,p⟩))
    simp only [orbitContent_class]
    funext i
    rw [Finset.sum_apply]
    exact colouringContent_sigma_sum c i

/-- The weight polynomial of independent blocks is the product of their orbit polynomials. -/
theorem orbitPolynomial_sigmaGroup (t : ℕ) :
    orbitPolynomial (sigmaPositionGroup H) t = ∏ a, orbitPolynomial (H a) t := by
  unfold orbitPolynomial
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (sigmaOrbitEquiv H t) _ _ (fun q => ?_)
  rw [orbitContent_sigma_sum, ← monomial_sum_one]
  congr 2
  ext i
  simp only [stripExponent_apply, Finset.sum_apply, Finsupp.finsetSum_apply]

end
end Foulkes.FixedScale.Parts
