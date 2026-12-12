import Foulkes.Plethysm.Content
import Foulkes.Finite.YoungCharacters

namespace Foulkes.FixedScale.Plethysm
open scoped BigOperators Classical
open OAI.Problem346.FiniteCharacter Foulkes.Finite Finset Representation
noncomputable section
variable {r s m v : ℕ}

abbrev Grid (m v : ℕ) := Fin m × Fin v
abbrev Perm := Equiv.Perm

/-- Keep the permutation of blocks as a separate coordinate so blocks
of cardinality zero are allowed too. -/
def group (m v : ℕ) : Subgroup (Perm (Fin m) × Perm (Grid m v)) where
  carrier := {p | ∃ π : Fin m → Perm (Fin v), ∀ i j, p.2 (i,j) = (p.1 i,π i j)}
  one_mem' := ⟨fun _ => 1, fun _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨π,hπ⟩ ⟨τ,hτ⟩
    refine ⟨fun i => π (b.1 i) * τ i,fun i j => ?_⟩
    change a.2 (b.2 (i,j)) = _
    rw [hτ,hπ]
    rfl
  inv_mem' := by
    rintro a ⟨π,hπ⟩
    refine ⟨fun i => (π (a.1.symm i)).symm,fun i j => ?_⟩
    apply a.2.injective
    change a.2 (a.2.symm (i,j)) = a.2 (a.1.symm i,(π (a.1.symm i)).symm j)
    rw [Equiv.apply_symm_apply,hπ,Equiv.apply_symm_apply (π _),Equiv.apply_symm_apply]

def outer (m v : ℕ) : group m v →* Perm (Fin m) :=
  (MonoidHom.fst _ _).comp (group m v).subtype

def inner (m v : ℕ) : group m v →* Perm (Grid m v) :=
  (MonoidHom.snd _ _).comp (group m v).subtype

def join (σ : Perm (Fin m)) (π : Fin m → Perm (Fin v)) : group m v :=
  ⟨(σ,⟨fun p => (σ p.1,π p.1 p.2),fun p => (σ.symm p.1,(π (σ.symm p.1)).symm p.2),
    by rintro ⟨i,j⟩; simp,by rintro ⟨i,j⟩; simp⟩),π,fun _ _ => rfl⟩

variable {l : Fin s → ℕ} {k : Fin r → ℕ}
abbrev OWord (m : ℕ) (l : Fin s → ℕ) := ContentColourings (Fin m) (Fin s) l
abbrev IWord (m v : ℕ) (k : Fin r → ℕ) := ContentColourings (Grid m v) (Fin r) k

local instance outerAction : MulAction (group m v) (OWord m l) :=
  MulAction.compHom _ (outer m v)
local instance innerAction : MulAction (group m v) (IWord m v k) :=
  MulAction.compHom _ (inner m v)

abbrev Words (m v : ℕ) (l : Fin s → ℕ) (k : Fin r → ℕ) := OWord m l × IWord m v k
abbrev Matrices (m v : ℕ) (l : Fin s → ℕ) (k : Fin r → ℕ) :=
  {c : Table s r v m // left c = l ∧ right c = k}

def record (p : Words m v l k) : Matrices m v l k :=
  ⟨table p.1.val p.2.val,funext fun i => (left_table _ _ i).trans (p.1.property i),
    funext fun i => (right_table _ _ i).trans (p.2.property i)⟩

theorem record_smul (g : group m v) (p : Words m v l k) : record (g • p) = record p := by
  obtain ⟨π,hπ⟩ := (g⁻¹).property
  have he : letter (g • p).1.val (g • p).2.val = letter p.1.val p.2.val ∘ g.val.1.symm := by
    funext i
    refine Prod.ext rfl ?_
    refine Eq.trans (congrArg counts ?_) (counts_permute
      (fun j => p.2.val (g.val.1.symm i,j)) (π i))
    funext j
    change p.2.val ((g⁻¹).val.2 (i,j)) = _
    rw [hπ]
    rfl
  apply Subtype.ext
  change counts (letter (g • p).1.val (g • p).2.val) = _
  rw [he]
  exact counts_permute _ _

theorem record_complete {p p' : Words m v l k} (h : record p = record p') :
    ∃ g : group m v, g • p' = p := by
  obtain ⟨σ,hσ⟩ := exists_reindex (f:=letter p.1.val p.2.val) (g:=letter p'.1.val p'.2.val)
    (congrArg Subtype.val h)
  choose π hπ using fun i => exists_reindex
    (f:=fun j => p.2.val (i,j)) (g:=fun j => p'.2.val (σ i,j)) (congrArg Prod.snd (hσ i)).symm
  refine ⟨(join σ π)⁻¹,Prod.ext (Subtype.ext (funext fun i => congrArg Prod.fst (hσ i))) ?_⟩
  apply Subtype.ext
  funext a
  exact hπ a.1 a.2

def orbitEquiv : OrbitSpace (group m v) (Words m v l k) ≃ Matrices m v l k := by
  let F : OrbitSpace (group m v) (Words m v l k) → Matrices m v l k :=
    Quotient.lift record (by
      rintro p q ⟨g,h⟩
      rw [← h,record_smul])
  refine Equiv.ofBijective F ⟨?_,?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    exact fun p p' h => Quotient.sound (record_complete h)
  · rintro ⟨c,h₁,h₂⟩
    obtain ⟨f,g,he⟩ := realize_table c
    have hf (i) : colouringContent f i = l i := by rw [← left_table f g,he,h₁]
    have hg (i) : colouringContent g i = k i := by rw [← right_table f g,he,h₂]
    exact ⟨orbitClass (G:=group m v) (show Words m v l k from (⟨f,hf⟩,⟨g,hg⟩)),Subtype.ext he⟩

theorem permutation_pairing (m v : ℕ) (l : Fin s → ℕ) (k : Fin r → ℕ) :
    characterPairing (fun g => (youngPermutationRep (Fin m) (Fin s) l).character (outer m v g))
      (fun g => (youngPermutationRep (Grid m v) (Fin r) k).character (inner m v g)) =
      (Nat.card (Matrices m v l k) : ℂ) := by
  rw [← Nat.card_congr (orbitEquiv (m:=m) (v:=v) (l:=l) (k:=k))]
  exact characterPairing_permutation (G:=group m v) (X:=OWord m l) (Y:=IWord m v k)

end
end Foulkes.FixedScale.Plethysm
