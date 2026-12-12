import Foulkes.Parts.WordRowDegreeProjection
import Foulkes.Parts.InvariantLift
import Mathlib.Analysis.InnerProductSpace.Subspace

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical InnerProductSpace
open Finset OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {v a t : ℕ}

/-- Closed degree-zero translations with rows restricted by a tail-degree predicate. -/
def wordClosedRows (P : (Fin v → ℕ) → Prop) :
    Submodule ℂ (WordEuclidean (Fin v × Fin a) (t + 1)) where
  carrier := {z | wordRowsProject P z = z ∧
    (∀ g : gridBlockGroup v a, wordEuclideanPerm g.val z = z) ∧
    ∀ i : Fin t, wordRowsProject P (wordLie 0 i.succ z) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hPx,hGx,hDx⟩ ⟨hPy,hGy,hDy⟩
    exact ⟨by rw [map_add,hPx,hPy],fun g => by rw [map_add,hGx,hGy],
      fun i => by rw [map_add,map_add,hDx,hDy,add_zero]⟩
  smul_mem' := by
    rintro c x ⟨hPx,hGx,hDx⟩
    exact ⟨by rw [map_smul,hPx],fun g => by rw [map_smul,hGx],
      fun i => by rw [map_smul,map_smul,hDx,smul_zero]⟩

theorem wordClosedRows_wordLie {P : (Fin v → ℕ) → Prop} {z : WordEuclidean (Fin v × Fin a) (t + 1)}
    (hz : z ∈ wordClosedRows P) (i j : Fin t) : wordLie i.succ j.succ z ∈ wordClosedRows P := by
  refine ⟨by rw [wordRowsProject_wordLie,hz.1],fun g => ?_,fun k => ?_⟩
  · rw [← wordLie_perm,hz.2.1]
  · have he := congrArg (fun H : Module.End ℂ (WordEuclidean (Fin v × Fin a) (t + 1)) => H z)
      (wordLie_commutator (I := Fin v × Fin a) 0 k.succ i.succ j.succ)
    by_cases h : k = i
    · subst k
      simp only [↓reduceIte,Fin.succ_ne_zero,sub_zero,LinearMap.sub_apply,Module.End.mul_apply] at he
      rw [sub_eq_iff_eq_add] at he
      rw [he,map_add,wordRowsProject_wordLie,hz.2.2,hz.2.2,map_zero,add_zero]
    · have h' : k.succ ≠ i.succ := fun he => h (Fin.succ_injective _ he)
      simp only [h',ite_false,Fin.succ_ne_zero,sub_zero,LinearMap.sub_apply,Module.End.mul_apply,
        LinearMap.zero_apply] at he
      rw [sub_eq_zero] at he
      rw [he,wordRowsProject_wordLie,hz.2.2,map_zero]

local instance : DecidableEq (Fin v × Fin a) := Classical.decEq _

/-- The allowed row profile is closed under changing one head letter to a tail letter.
Consequently its discarded part is preserved by translations. -/
def RowMaskUpward (P : (Fin v → ℕ) → Prop) : Prop :=
  ∀ (w : TranslationGridWord v a t) p (i : Fin t), P (wordTailRowDegree w) → w p = 0 →
    P (wordTailRowDegree (Function.update w p i.succ))

theorem wordRowsProject_raising_project (P : (Fin v → ℕ) → Prop) (hP : RowMaskUpward (a := a) (t := t) P)
    (z : WordEuclidean (Fin v × Fin a) (t + 1)) (i : Fin t) :
    wordRowsProject P (wordLie 0 i.succ (wordRowsProject P z)) = wordRowsProject P (wordLie 0 i.succ z) := by
  simp only [wordLie,LinearMap.sum_apply,map_sum]
  apply sum_congr rfl
  intro p _
  apply PiLp.ext
  intro w
  simp only [wordRowsProject_apply,wordLieSlot_apply]
  by_cases hw : P (wordTailRowDegree w)
  · by_cases hc : w p = 0
    · rw [ite_eq_left hw,ite_eq_left hw,ite_eq_left hc,ite_eq_left hc,
        ite_eq_left (hP w p i hw hc)]
    · simp [hw,hc]
  · simp [hw]

theorem wordRowsProject_project_of_le {P Q : (Fin v → ℕ) → Prop} (hPQ : ∀ n, P n → Q n)
    (z : WordEuclidean (Fin v × Fin a) (t + 1)) :
    wordRowsProject P (wordRowsProject Q z) = wordRowsProject P z := by
  apply PiLp.ext
  intro w
  simp only [wordRowsProject_apply]
  by_cases hw : P (wordTailRowDegree w)
  · simp [hw,hPQ _ hw]
  · simp [hw]

theorem wordClosedRows_project {P Q : (Fin v → ℕ) → Prop} (hPQ : ∀ n, P n → Q n)
    (hP : RowMaskUpward (a := a) (t := t) P)
    (hSym : ∀ (n : Fin v → ℕ) (σ : Equiv.Perm (Fin v)), P (n ∘ σ) ↔ P n)
    {z : WordEuclidean (Fin v × Fin a) (t + 1)} (hz : z ∈ wordClosedRows Q) :
    wordRowsProject P z ∈ wordClosedRows P := by
  refine ⟨wordRowsProject_project_of_le (fun _ h => h) z,fun g => ?_,fun i => ?_⟩
  · rw [← wordRowsProject_perm P hSym g,hz.2.1]
  · rw [wordRowsProject_raising_project P hP,← wordRowsProject_project_of_le hPQ,hz.2.2,map_zero]

def WordTailHighest (μ : Fin t → ℕ) (z : WordEuclidean (Fin v × Fin a) (t + 1)) : Prop :=
  (∀ i, wordLie i.succ i.succ z = (μ i : ℂ) • z) ∧
  ∀ i j : Fin t, i < j → wordLie i.succ j.succ z = 0

/-- A closed quotient vector of a specified highest tail weight admits a
closed lift of the same highest weight whenever it has a closed lift. -/
theorem wordClosedRows_highest_lift (P Q : (Fin v → ℕ) → Prop) (μ : Fin t → ℕ)
    (w : WordEuclidean (Fin v × Fin a) (t + 1)) (hW : WordTailHighest μ w)
    (hLift : ∃ z ∈ wordClosedRows Q, wordRowsProject P z = w) :
    ∃ z ∈ wordClosedRows Q, wordRowsProject P z = w ∧ WordTailHighest μ z := by
  let W := WordEuclidean (Fin v × Fin a) (t + 1)
  let T : ↥(wordClosedRows Q (a := a) (t := t)) →ₗ[ℂ] W := (wordRowsProject P).comp (wordClosedRows Q).subtype
  let A := Fin t × Fin t
  let F (i : A) : Module.End ℂ W := wordLie i.1.succ i.2.succ
  let F' (i : A) : Module.End ℂ ↥(wordClosedRows Q (a := a) (t := t)) :=
    (F i).restrict (fun z hz => wordClosedRows_wordLie hz i.1 i.2)
  let s : Set A := {i | i.1 ≤ i.2}
  let χ : A → ℂ := fun i => if i.1 = i.2 then (μ i.1 : ℂ) else 0
  have hRange : w ∈ T.range := by
    obtain ⟨z,hz,h⟩ := hLift
    exact ⟨⟨z,hz⟩,h⟩
  have hEig (i : A) (hi : i ∈ s) : F i w = χ i • w := by
    change i.1 ≤ i.2 at hi
    rcases lt_or_eq_of_le hi with h | h
    · simp [F,χ,h.ne,hW.2 _ _ h]
    · change wordLie i.1.succ i.2.succ w = (if i.1 = i.2 then (μ i.1 : ℂ) else 0) • w
      rw [ite_eq_left h,← h]
      exact hW.1 _
  have hOp (i : A) (z : ↥(wordClosedRows Q (a := a) (t := t))) :
      T (F' i z) = F i (T z) := wordRowsProject_wordLie P _ _ z.val
  have hAdj (i : A) (u z : ↥(wordClosedRows Q (a := a) (t := t))) :
      ⟪F' i.swap u,z⟫_ℂ = ⟪u,F' i z⟫_ℂ := by
    change ⟪wordLie i.2.succ i.1.succ u.val,z.val⟫_ℂ = ⟪u.val,wordLie i.1.succ i.2.succ z.val⟫_ℂ
    rw [← wordLie_adjoint i.1.succ i.2.succ,LinearMap.adjoint_inner_left]
  obtain ⟨z,hz,hzEig⟩ := exists_eigen_preimage_of_inner
    (V := ↥(wordClosedRows Q (a := a) (t := t))) (W := W) T F' F Prod.swap hOp hAdj s χ w hRange hEig
  refine ⟨z.val,z.property,hz,?_⟩
  constructor
  · intro i
    have hi : (i,i) ∈ s := by change i ≤ i; exact le_rfl
    have h := congrArg Subtype.val (hzEig (i,i) hi)
    change wordLie i.succ i.succ z.val = (if i = i then (μ i : ℂ) else 0) • z.val at h
    rwa [ite_eq_left rfl] at h
  · intro i j hij
    have hi : (i,j) ∈ s := by change i ≤ j; exact hij.le
    have h := congrArg Subtype.val (hzEig (i,j) hi)
    change wordLie i.succ j.succ z.val = (if i = j then (μ i : ℂ) else 0) • z.val at h
    rwa [ite_eq_right hij.ne,zero_smul] at h

end
end Foulkes.FixedScale.Parts
