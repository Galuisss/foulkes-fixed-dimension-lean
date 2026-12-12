import Foulkes.Parts.WordTailSection
import Foulkes.Parts.WordClosedRows

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {I : Type} [Fintype I] {t : ℕ}

private def tailKernelErase (p : I) (A : Matrix (Fin t) (Fin t) ℂ)
    (u w : PositionColourings I (Fin (t + 1))) : ℂ :=
  ∏ x ∈ univ.erase p, tailMatrix A (u x) (w x)

private theorem tailKernel_split (p : I) (A : Matrix (Fin t) (Fin t) ℂ)
    (u w : PositionColourings I (Fin (t + 1))) :
    colourChangeKernel (tailMatrix A) u w = tailKernelErase p A u w * tailMatrix A (u p) (w p) :=
  (prod_erase_mul _ _ (mem_univ p)).symm

private theorem tailKernelErase_update_left (p : I) (A : Matrix (Fin t) (Fin t) ℂ)
    (u w : PositionColourings I (Fin (t + 1))) (i : Fin (t + 1)) :
    tailKernelErase p A (Function.update u p i) w = tailKernelErase p A u w := by
  unfold tailKernelErase
  apply prod_congr rfl
  intro x hx
  rw [Function.update_of_ne (mem_erase.1 hx).1]

private theorem tailKernelErase_update_right (p : I) (A : Matrix (Fin t) (Fin t) ℂ)
    (u w : PositionColourings I (Fin (t + 1))) (i : Fin (t + 1)) :
    tailKernelErase p A u (Function.update w p i) = tailKernelErase p A u w := by
  unfold tailKernelErase
  apply prod_congr rfl
  intro x hx
  rw [Function.update_of_ne (mem_erase.1 hx).1]

theorem wordLieSlot_tailMatrix (p : I) (A : Matrix (Fin t) (Fin t) ℂ) (i : Fin t)
    (z : WordEuclidean I (t + 1)) :
    wordLieSlot p 0 i.succ (wordEuclideanAction (tailMatrix A) z) =
      ∑ j : Fin t, A i j • wordEuclideanAction (tailMatrix A) (wordLieSlot p 0 j.succ z) := by
  apply PiLp.ext
  intro u
  simp only [wordLieSlot_apply,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]
  by_cases hu : u p = 0
  · rw [ite_eq_left hu,wordEuclideanAction_apply]
    have hL (w : PositionColourings I (Fin (t + 1))) :
        colourChangeKernel (tailMatrix A) (Function.update u p i.succ) w =
          tailKernelErase p A u w * tailMatrix A i.succ (w p) := by
      rw [tailKernel_split p,tailKernelErase_update_left,Function.update_self]
    have hR (j : Fin t) : wordEuclideanAction (tailMatrix A) (wordLieSlot p 0 j.succ z) u =
        ∑ w : PositionColourings I (Fin (t + 1)), if w p = j.succ then z w * tailKernelErase p A u w else 0 := by
      rw [wordEuclideanAction_apply, ← Equiv.sum_comp (wordLieSwap p 0 j.succ)
        (fun w => wordLieSlot p 0 j.succ z w * colourChangeKernel (tailMatrix A) u w)]
      apply sum_congr rfl
      intro w _
      change wordLieSlot p 0 j.succ z (wordLieSwap p 0 j.succ w) *
        colourChangeKernel (tailMatrix A) u (wordLieSwap p 0 j.succ w) = _
      rw [wordLieSwap_apply,wordLieSlot_apply,Function.update_self]
      by_cases hw : w p = j.succ
      · have he : Function.update w p j.succ = w := by rw [← hw,Function.update_eq_self]
        rw [hw,Equiv.swap_apply_right,ite_eq_left rfl,Function.update_idem,he,ite_eq_left rfl,
          tailKernel_split p,tailKernelErase_update_right,Function.update_self,hu,tailMatrix_at_head,mul_one]
      · have hσ : Equiv.swap (0 : Fin (t + 1)) j.succ (w p) ≠ 0 := fun h =>
          hw ((Equiv.swap 0 j.succ).injective (h.trans (Equiv.swap_apply_right 0 j.succ).symm))
        rw [ite_eq_right hσ,ite_eq_right hw,zero_mul]
    simp only [hL,hR,mul_sum]
    rw [sum_comm (f := fun (j : Fin t) (w : PositionColourings I (Fin (t + 1))) =>
      A i j * (if w p = j.succ then z w * tailKernelErase p A u w else 0))]
    apply sum_congr rfl
    intro w _
    cases w p using Fin.cases with
    | zero =>
      rw [tailMatrix_at_mixed _ _ _ (by simp),mul_zero,mul_zero]
      symm
      apply sum_eq_zero
      intro j _
      rw [ite_eq_right (Ne.symm (Fin.succ_ne_zero j)),mul_zero]
    | succ j =>
      rw [tailMatrix_at_tail,sum_eq_single j]
      · rw [ite_eq_left rfl]
        ring
      · intro j' _ hj'
        rw [ite_eq_right (fun he => hj' (Fin.succ_injective _ he).symm),mul_zero]
      · simp
  · rw [ite_eq_right hu]
    symm
    apply sum_eq_zero
    intro j _
    rw [wordEuclideanAction_apply,mul_sum]
    apply sum_eq_zero
    intro w _
    by_cases hw : w p = 0
    · rw [tailKernel_split p,hw,tailMatrix_at_mixed _ _ _ (by simp [hu]),mul_zero,mul_zero,mul_zero]
    · rw [wordLieSlot_apply,ite_eq_right hw,zero_mul,mul_zero]

/-- Translation covaries with the entire linear tail action. -/
theorem wordLie_tailMatrix (A : Matrix (Fin t) (Fin t) ℂ) (i : Fin t) (z : WordEuclidean I (t + 1)) :
    wordLie 0 i.succ (wordEuclideanAction (tailMatrix A) z) =
      ∑ j, A i j • wordEuclideanAction (tailMatrix A) (wordLie 0 j.succ z) := by
  simp only [wordLie,LinearMap.sum_apply,wordLieSlot_tailMatrix,map_sum,smul_sum]
  exact sum_comm

private theorem wordTailRowDegree_eq_of_tailPositions {v a : ℕ} {u w : TranslationGridWord v a t}
    (h : wordTailPositions u = wordTailPositions w) :
    wordTailRowDegree u = wordTailRowDegree w := by
  funext r
  apply congrArg card
  ext p
  have he := congrArg (fun s : Finset (Fin v × Fin a) => (r,p) ∈ s) h
  simpa [wordTailPositions] using he

theorem wordRowsProject_tailMatrix {v a : ℕ} (P : (Fin v → ℕ) → Prop) (A : Matrix (Fin t) (Fin t) ℂ)
    (z : WordEuclidean (Fin v × Fin a) (t + 1)) :
    wordRowsProject P (wordEuclideanAction (tailMatrix A) z) =
      wordEuclideanAction (tailMatrix A) (wordRowsProject P z) := by
  apply PiLp.ext
  intro u
  rw [wordRowsProject_apply,wordEuclideanAction_apply,wordEuclideanAction_apply]
  by_cases hu : P (wordTailRowDegree u)
  · rw [ite_eq_left hu]
    apply sum_congr rfl
    intro w _
    by_cases h : wordTailPositions u = wordTailPositions w
    · rw [wordRowsProject_apply,ite_eq_left ((wordTailRowDegree_eq_of_tailPositions h) ▸ hu)]
    · rw [colourChangeKernel_tailMatrix_eq_zero A u w h,mul_zero,mul_zero]
  · rw [ite_eq_right hu]
    symm
    apply sum_eq_zero
    intro w _
    by_cases h : wordTailPositions u = wordTailPositions w
    · rw [wordRowsProject_apply,ite_eq_right ((wordTailRowDegree_eq_of_tailPositions h) ▸ hu),zero_mul]
    · rw [colourChangeKernel_tailMatrix_eq_zero A u w h,mul_zero]

theorem wordEuclideanAction_perm (A : Matrix (Fin t) (Fin t) ℂ) (g : Equiv.Perm I) (z : WordEuclidean I t) :
    wordEuclideanPerm g (wordEuclideanAction A z) = wordEuclideanAction A (wordEuclideanPerm g z) := by
  apply PiLp.ext
  intro u
  rw [wordEuclideanPerm_apply,wordEuclideanAction_apply,wordEuclideanAction_apply]
  rw [← Equiv.sum_comp (MulAction.toPerm g) (fun w => wordEuclideanPerm g z w * colourChangeKernel A u w)]
  apply sum_congr rfl
  intro w _
  change z w * colourChangeKernel A (g⁻¹ • u) w =
    wordEuclideanPerm g z (g • w) * colourChangeKernel A u (g • w)
  rw [wordEuclideanPerm_apply,inv_smul_smul]
  have he := colourChangeKernel_perm A g (g⁻¹ • u) w
  rw [smul_inv_smul] at he
  rw [he]

theorem wordClosedRows_tailMatrix {v a : ℕ} {P : (Fin v → ℕ) → Prop}
    {z : WordEuclidean (Fin v × Fin a) (t + 1)} (hz : z ∈ wordClosedRows P)
    (A : Matrix (Fin t) (Fin t) ℂ) : wordEuclideanAction (tailMatrix A) z ∈ wordClosedRows P := by
  refine ⟨by rw [wordRowsProject_tailMatrix,hz.1],fun g => by rw [wordEuclideanAction_perm,hz.2.1],?_⟩
  intro i
  rw [wordLie_tailMatrix,map_sum]
  apply sum_eq_zero
  intro j _
  rw [map_smul,wordRowsProject_tailMatrix,hz.2.2,map_zero,smul_zero]

end
end Foulkes.FixedScale.Parts
