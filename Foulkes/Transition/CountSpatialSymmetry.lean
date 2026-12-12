import Foulkes.Transition.CurveMoments
import Foulkes.Transition.CountCenteredPressure
import Foulkes.FixedScale.Spatial.Symmetry

namespace Foulkes.FixedScale.Transition

open Finset Equiv
open scoped BigOperators Classical
noncomputable section

private def relabelPositiveAtom {r d : ℕ} (σ : Perm (Fin (r+1))) (a : PositiveAlphabet r d) :
    PositiveAlphabet r d :=
  ⟨⟨a.val.1,(LargeBox.permute a.val.1.val (Spatial.extend σ)) a.val.2⟩,by
    obtain ⟨i,hi⟩ := a.property
    refine ⟨σ.symm i,?_⟩
    change 0 < a.val.2.val ((σ (σ.symm i)).succ)
    rwa [σ.apply_symm_apply i]⟩

private def positiveAtomPerm {r d : ℕ} (σ : Perm (Fin (r+1))) :
    Perm (PositiveAlphabet r d) where
  toFun := relabelPositiveAtom σ
  invFun := relabelPositiveAtom σ.symm
  left_inv a := by
    apply Subtype.ext
    refine Sigma.ext (by rfl) ?_
    apply heq_of_eq
    apply Subtype.ext
    funext i
    cases i using Fin.cases <;> simp [relabelPositiveAtom,LargeBox.permute,Spatial.extend]
  right_inv a := by
    apply Subtype.ext
    refine Sigma.ext (by rfl) ?_
    apply heq_of_eq
    apply Subtype.ext
    funext i
    cases i using Fin.cases <;> simp [relabelPositiveAtom,LargeBox.permute,Spatial.extend]

private theorem positiveWeight_relabel {R : Type*} [CommRing R] {r d : ℕ}
    (σ : Perm (Fin (r+1))) (u : Fin (r+2) → R) (a : PositiveAlphabet r d) :
    positiveWeight (u ∘ Spatial.extend σ) (positiveAtomPerm σ a) = positiveWeight u a := by
  change (∏ i, (u (Spatial.extend σ i)) ^ a.val.2.val (Spatial.extend σ i)) =
    ∏ i, u i ^ a.val.2.val i
  exact Equiv.prod_comp (Spatial.extend σ) (fun i => u i ^ a.val.2.val i)

/-- The complex positive-color pressure is invariant under relabeling
the spatial coordinates after the distinguished zero-color axis. -/
theorem complexPositiveCountPressure_relabel {r d : ℕ} (σ : Perm (Fin (r+1)))
    (u : Fin (r+2) → ℂ) (z : ℂ) :
    complexPositiveCountPressure d (u ∘ Spatial.extend σ) z = complexPositiveCountPressure d u z := by
  unfold complexPositiveCountPressure
  symm
  apply Fintype.sum_equiv (positiveAtomPerm (d:=d) σ)
  intro a
  rw [positiveWeight_relabel]

theorem complexPositiveCountMean_relabel {r d : ℕ} (σ : Perm (Fin (r+1)))
    (u : Fin (r+2) → ℂ) (z : ℂ) :
    complexPositiveCountMean d (u ∘ Spatial.extend σ) z = complexPositiveCountMean d u z := by
  unfold complexPositiveCountMean
  symm
  apply Fintype.sum_equiv (positiveAtomPerm (d:=d) σ)
  intro a
  rw [positiveWeight_relabel]

/-- The actual logarithmic insertion is invariant under all the
relabelings used in the within-group spatial alternation. -/
theorem complexCountInsertion_relabel {r a b : ℕ} (σ : Perm (Fin (r+1)))
    (p : ℂ) (u : Fin (r+2) → ℂ) (z : ℂ) (s : ℝ) (w : ℂ) :
    complexCountInsertion a b p (u ∘ Spatial.extend σ) z s w =
      complexCountInsertion a b p u z s w := by
  simp only [complexCountInsertion,complexPositiveCountPressure_relabel]

end
end Foulkes.FixedScale.Transition
