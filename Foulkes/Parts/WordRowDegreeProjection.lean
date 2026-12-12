import Foulkes.Parts.TranslationPolynomialSector

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {v a t : ℕ}

local instance : DecidableEq (Fin v × Fin a) := Classical.decEq _

/-- The number of non-head letters in each row of a rectangular word. -/
def wordTailRowDegree (w : TranslationGridWord v a t) (r : Fin v) : ℕ :=
  (univ.filter (fun p : Fin a => w (r,p) ≠ 0)).card

theorem wordTailRowDegree_update (w : TranslationGridWord v a t) (p : Fin v × Fin a)
    (i : Fin t) (h : w p ≠ 0) :
    wordTailRowDegree (Function.update w p i.succ) = wordTailRowDegree w := by
  funext r
  apply congrArg Finset.card
  ext k
  simp only [mem_filter,mem_univ,true_and]
  by_cases h' : (r,k) = p
  · rw [h',Function.update_self]
    simp [h]
  · rw [Function.update_of_ne h']

theorem wordTailRowDegree_smul (g : gridBlockGroup v a) (w : TranslationGridWord v a t) :
    ∃ σ : Equiv.Perm (Fin v), wordTailRowDegree (g.val • w) = fun r => wordTailRowDegree w (σ r) := by
  obtain ⟨σ,τ,hg⟩ := grid_block_decompose g
  refine ⟨σ.symm,funext fun r => ?_⟩
  unfold wordTailRowDegree
  change #{p : Fin a | w (g.val.symm (r,p)) ≠ 0} = _
  rw [hg]
  change #{p : Fin a | w (σ.symm r,(τ r).symm p) ≠ 0} = _
  rw [card_filter,card_filter]
  exact Equiv.sum_comp (τ r).symm (fun p : Fin a => if w (σ.symm r,p) ≠ 0 then (1 : ℕ) else 0)

/-- Projection onto any prescribed profile of tail degrees. -/
def wordRowsProject (P : (Fin v → ℕ) → Prop) :
    Module.End ℂ (WordEuclidean (Fin v × Fin a) (t + 1)) where
  toFun z := WithLp.toLp 2 (fun w => if P (wordTailRowDegree w) then z w else 0)
  map_add' z y := by
    apply PiLp.ext
    intro w
    by_cases h : P (wordTailRowDegree w) <;> simp [h]
  map_smul' c z := by
    apply PiLp.ext
    intro w
    by_cases h : P (wordTailRowDegree w) <;> simp [h]

theorem wordRowsProject_apply (P : (Fin v → ℕ) → Prop)
    (z : WordEuclidean (Fin v × Fin a) (t + 1)) (w : TranslationGridWord v a t) :
    wordRowsProject P z w = if P (wordTailRowDegree w) then z w else 0 := rfl

theorem wordRowsProject_wordLieSlot (P : (Fin v → ℕ) → Prop) (p : Fin v × Fin a) (i j : Fin t)
    (z : WordEuclidean (Fin v × Fin a) (t + 1)) :
    wordRowsProject P (wordLieSlot p i.succ j.succ z) =
      wordLieSlot p i.succ j.succ (wordRowsProject P z) := by
  apply PiLp.ext
  intro w
  simp only [wordRowsProject_apply,wordLieSlot_apply]
  by_cases hw : w p = i.succ
  · have h : w p ≠ 0 := fun h => Fin.succ_ne_zero i (hw.symm.trans h)
    rw [ite_eq_left hw,ite_eq_left hw,wordTailRowDegree_update _ _ _ h]
  · simp [hw]

theorem wordRowsProject_wordLie (P : (Fin v → ℕ) → Prop) (i j : Fin t)
    (z : WordEuclidean (Fin v × Fin a) (t + 1)) :
    wordRowsProject P (wordLie i.succ j.succ z) =
      wordLie i.succ j.succ (wordRowsProject P z) := by
  simp only [wordLie,LinearMap.sum_apply,map_sum,wordRowsProject_wordLieSlot]

theorem wordRowsProject_perm (P : (Fin v → ℕ) → Prop)
    (hP : ∀ (n : Fin v → ℕ) (σ : Equiv.Perm (Fin v)), P (n ∘ σ) ↔ P n)
    (g : gridBlockGroup v a) (z : WordEuclidean (Fin v × Fin a) (t + 1)) :
    wordRowsProject P (wordEuclideanPerm g.val z) =
      wordEuclideanPerm g.val (wordRowsProject P z) := by
  apply PiLp.ext
  intro w
  obtain ⟨σ,hσ⟩ := wordTailRowDegree_smul (g⁻¹) w
  simp only [wordRowsProject_apply,wordEuclideanPerm_apply]
  rw [show wordTailRowDegree (g.val⁻¹ • w) = wordTailRowDegree w ∘ σ from hσ,hP]

/-- If a row predicate depends only on the monomial exponent, word projection
keeps exactly those coded coefficients satisfying the corresponding predicate. -/
theorem translationGridCode_project_coeff (P : (Fin v → ℕ) → Prop)
    (Q : (TranslationAlphabet a t →₀ ℕ) → Prop)
    (hPQ : ∀ w : TranslationGridWord v a t, P (wordTailRowDegree w) ↔ Q (translationGridExponent w))
    (z : WordEuclidean (Fin v × Fin a) (t + 1)) (b : TranslationAlphabet a t →₀ ℕ) :
    (translationGridCode (wordRowsProject P z)).coeff b =
      if Q b then (translationGridCode z).coeff b else 0 := by
  simp only [translationGridCode_apply,MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,
    wordRowsProject_apply,translationGridMonomial_eq,MvPolynomial.coeff_monomial]
  by_cases hQ : Q b
  · rw [ite_eq_left hQ]
    apply sum_congr rfl
    intro w _
    by_cases h : translationGridExponent w = b
    · rw [ite_eq_left ((hPQ w).2 (h.symm ▸ hQ))]
    · rw [ite_eq_right h,smul_zero,smul_zero]
  · rw [ite_eq_right hQ]
    apply sum_eq_zero
    intro w _
    by_cases h : translationGridExponent w = b
    · rw [ite_eq_right (fun hP => hQ (h ▸ (hPQ w).1 hP)),zero_smul]
    · rw [ite_eq_right h,smul_zero]

end
end Foulkes.FixedScale.Parts
