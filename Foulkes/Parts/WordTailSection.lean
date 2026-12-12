import Foulkes.Parts.WordLieHighest

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset OAI.Problem346.FiniteCharacter

noncomputable section

variable {I : Type} [Fintype I] {t n : ℕ}

def wordTailPositions (w : PositionColourings I (Fin (t + 1))) : Finset I :=
  univ.filter (fun p => w p ≠ 0)

abbrev TailSupport (I : Type) (n : ℕ) := {s : Finset I // s.card = n}

def tailPositionEquiv (s : TailSupport I n) : ↥s.val ≃ Fin n :=
  Fintype.equivOfCardEq (by rw [Fintype.card_coe,s.property,Fintype.card_fin])

def tailFill (s : TailSupport I n) (w : PositionColourings (Fin n) (Fin t)) :
    PositionColourings I (Fin (t + 1)) :=
  fun p => if h : p ∈ s.val then (w (tailPositionEquiv s ⟨p,h⟩)).succ else 0

theorem wordTailPositions_tailFill (s : TailSupport I n) (w : PositionColourings (Fin n) (Fin t)) :
    wordTailPositions (tailFill s w) = s.val := by
  ext p
  by_cases h : p ∈ s.val <;> simp [wordTailPositions,tailFill,h]

private def tailRead (s : TailSupport I n)
    (w : {w : PositionColourings I (Fin (t + 1)) // wordTailPositions w = s.val}) :
    PositionColourings (Fin n) (Fin t) :=
  fun i => (w.val ((tailPositionEquiv s).symm i).val).pred (by
    have h : ((tailPositionEquiv s).symm i).val ∈ wordTailPositions w.val := by
      rw [w.property]
      exact ((tailPositionEquiv s).symm i).property
    exact (mem_filter.1 h).2)

private theorem tailRead_succ (s : TailSupport I n)
    (w : {w : PositionColourings I (Fin (t + 1)) // wordTailPositions w = s.val}) (i : Fin n) :
    (tailRead s w i).succ = w.val ((tailPositionEquiv s).symm i).val :=
  Fin.succ_pred _ _

def tailFillEquiv (s : TailSupport I n) :
    PositionColourings (Fin n) (Fin t) ≃
      {w : PositionColourings I (Fin (t + 1)) // wordTailPositions w = s.val} where
  toFun w := ⟨tailFill s w,wordTailPositions_tailFill s w⟩
  invFun := tailRead s
  left_inv w := by
    funext i
    apply Fin.succ_injective _
    rw [tailRead_succ]
    change tailFill s w ((tailPositionEquiv s).symm i).val = (w i).succ
    simp [tailFill,((tailPositionEquiv s).symm i).property]
  right_inv w := by
    apply Subtype.ext
    funext p
    change tailFill s (tailRead s w) p = w.val p
    by_cases hp : p ∈ s.val
    · rw [tailFill,dite_eq_left hp,tailRead_succ]
      simp
    · rw [tailFill,dite_eq_right hp]
      by_contra hn
      exact hp (w.property ▸ mem_filter.2 ⟨mem_univ p,Ne.symm hn⟩)

/-- Extend a color substitution by fixing the head letter. -/
def tailMatrix (A : Matrix (Fin t) (Fin t) ℂ) : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ :=
  Matrix.of (Fin.cases (Fin.cons 1 0) (fun i => Fin.cons 0 (A i)))

theorem tailMatrix_at_head (A : Matrix (Fin t) (Fin t) ℂ) :
    tailMatrix A 0 0 = 1 := rfl

theorem tailMatrix_at_tail (A : Matrix (Fin t) (Fin t) ℂ) (i j : Fin t) :
    tailMatrix A i.succ j.succ = A i j := rfl

theorem tailMatrix_at_mixed (A : Matrix (Fin t) (Fin t) ℂ) (x y : Fin (t + 1))
    (h : ¬ (x = 0 ↔ y = 0)) : tailMatrix A x y = 0 := by
  cases x using Fin.cases <;> cases y using Fin.cases
  · simp at h
  · rfl
  · rfl
  · simp at h

theorem colourChangeKernel_tailMatrix_eq_zero (A : Matrix (Fin t) (Fin t) ℂ)
    (u w : PositionColourings I (Fin (t + 1))) (h : wordTailPositions u ≠ wordTailPositions w) :
    colourChangeKernel (tailMatrix A) u w = 0 := by
  obtain ⟨p,hp⟩ : ∃ p : I, ¬ (u p = 0 ↔ w p = 0) := by
    by_contra! he
    apply h
    ext p
    simp [wordTailPositions,he p]
  exact prod_eq_zero (mem_univ p) (tailMatrix_at_mixed A _ _ hp)

theorem colourChangeKernel_tailFill (A : Matrix (Fin t) (Fin t) ℂ) (s : TailSupport I n)
    (u w : PositionColourings (Fin n) (Fin t)) :
    colourChangeKernel (tailMatrix A) (tailFill s u) (tailFill s w) = colourChangeKernel A u w := by
  let F (p : I) := tailMatrix A (tailFill s u p) (tailFill s w p)
  change (∏ p, F p) = _
  have hRestrict : (∏ p ∈ s.val, F p) = ∏ p, F p := by
    have he : (univ.filter (· ∈ s.val)) = s.val := by ext x; simp
    rw [← he]
    exact prod_filter_of_ne (fun p _ h => by
      by_contra hp
      exact h (by simp [F,tailFill,hp,tailMatrix_at_head]))
  rw [← hRestrict,prod_subtype s.val (fun _ => Iff.rfl)]
  have hF (p : ↥s.val) : F p.val = A (u (tailPositionEquiv s p)) (w (tailPositionEquiv s p)) := by
    simp [F,tailFill,p.property,tailMatrix_at_tail]
  simp only [hF,colourChangeKernel]
  exact Equiv.prod_comp (tailPositionEquiv s) (fun p : Fin n => A (u p) (w p))

/-- Read one fixed set of tail positions as a word of length n. -/
def wordTailSection (s : TailSupport I n) :
    WordEuclidean I (t + 1) →ₗ[ℂ] WordEuclidean (Fin n) t where
  toFun z := WithLp.toLp 2 (fun w => z (tailFill s w))
  map_add' z y := by
    apply PiLp.ext
    intro w
    rfl
  map_smul' c z := by
    apply PiLp.ext
    intro w
    rfl

/-- Colored matrix action respects the decomposition into head and tail positions. -/
theorem wordTailSection_matrix (A : Matrix (Fin t) (Fin t) ℂ) (s : TailSupport I n)
    (z : WordEuclidean I (t + 1)) :
    wordTailSection s (wordEuclideanAction (tailMatrix A) z) =
      wordEuclideanAction A (wordTailSection s z) := by
  apply PiLp.ext
  intro u
  change wordEuclideanAction (tailMatrix A) z (tailFill s u) =
    wordEuclideanAction A (wordTailSection s z) u
  rw [wordEuclideanAction_apply,wordEuclideanAction_apply]
  let F (w : PositionColourings I (Fin (t + 1))) := z w * colourChangeKernel (tailMatrix A) (tailFill s u) w
  change (∑ w, F w) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (fun w => wordTailPositions w = s.val) F]
  have hz : (∑ w : {w : PositionColourings I (Fin (t + 1)) // wordTailPositions w ≠ s.val}, F w.val) = 0 := by
    apply sum_eq_zero
    intro w _
    change z w.val * colourChangeKernel (tailMatrix A) (tailFill s u) w.val = 0
    rw [colourChangeKernel_tailMatrix_eq_zero A _ _ (by rw [wordTailPositions_tailFill]; exact w.property.symm),
      mul_zero]
  rw [hz,add_zero]
  have he := Equiv.sum_comp (tailFillEquiv (t := t) s) (fun w => F w.val)
  rw [← he]
  apply sum_congr rfl
  intro w _
  change z (tailFill s w) * colourChangeKernel (tailMatrix A) (tailFill s u) (tailFill s w) = _
  rw [colourChangeKernel_tailFill]
  rfl

end
end Foulkes.FixedScale.Parts
