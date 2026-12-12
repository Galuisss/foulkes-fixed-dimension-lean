import Foulkes.Parts.WordTailSection

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset OAI.Problem346.FiniteCharacter

noncomputable section

variable {I : Type} [Fintype I] {t n : ℕ}

def assembleTailSections :
    (TailSupport I n → WordEuclidean (Fin n) t) →ₗ[ℂ] WordEuclidean I (t + 1) where
  toFun v := WithLp.toLp 2 (fun w =>
    if h : (wordTailPositions w).card = n then
      v ⟨wordTailPositions w,h⟩ ((tailFillEquiv ⟨wordTailPositions w,h⟩).symm ⟨w,rfl⟩)
    else 0)
  map_add' v y := by
    apply PiLp.ext
    intro w
    by_cases h : (wordTailPositions w).card = n <;> simp [h]
  map_smul' c v := by
    apply PiLp.ext
    intro w
    by_cases h : (wordTailPositions w).card = n <;> simp [h]

theorem assembleTailSections_apply (v : TailSupport I n → WordEuclidean (Fin n) t)
    (w : PositionColourings I (Fin (t + 1))) (h : (wordTailPositions w).card = n) :
    assembleTailSections v w =
      v ⟨wordTailPositions w,h⟩ ((tailFillEquiv ⟨wordTailPositions w,h⟩).symm ⟨w,rfl⟩) :=
  dite_eq_left h

theorem assembleTailSections_apply_zero (v : TailSupport I n → WordEuclidean (Fin n) t)
    (w : PositionColourings I (Fin (t + 1))) (h : (wordTailPositions w).card ≠ n) :
    assembleTailSections v w = 0 :=
  dite_eq_right h

theorem wordTailSection_assemble (v : TailSupport I n → WordEuclidean (Fin n) t) (s : TailSupport I n) :
    wordTailSection s (assembleTailSections v) = v s := by
  apply PiLp.ext
  intro w
  change assembleTailSections v (tailFill s w) = _
  have hs : (wordTailPositions (tailFill s w)).card = n :=
    (congrArg Finset.card (wordTailPositions_tailFill s w)).trans s.property
  rw [assembleTailSections_apply _ _ hs]
  have he : (⟨wordTailPositions (tailFill s w),hs⟩ : TailSupport I n) = s :=
    Subtype.ext (wordTailPositions_tailFill s w)
  have hw : tailFillEquiv (t := t) ⟨wordTailPositions (tailFill s w),hs⟩ w = ⟨tailFill s w,rfl⟩ := by
    apply Subtype.ext
    change tailFill ⟨wordTailPositions (tailFill s w),hs⟩ w = tailFill s w
    rw [he]
  rw [← hw,Equiv.symm_apply_apply,he]

theorem assembleTailSections_section (z : WordEuclidean I (t + 1))
    (hz : ∀ w, (wordTailPositions w).card ≠ n → z w = 0) :
    assembleTailSections (fun s : TailSupport I n => wordTailSection s z) = z := by
  apply PiLp.ext
  intro w
  by_cases hs : (wordTailPositions w).card = n
  · rw [assembleTailSections_apply _ _ hs]
    change z ((tailFillEquiv (t := t) ⟨wordTailPositions w,hs⟩)
      ((tailFillEquiv (t := t) ⟨wordTailPositions w,hs⟩).symm ⟨w,rfl⟩)).val = _
    rw [Equiv.apply_symm_apply]
  · rw [assembleTailSections_apply_zero _ _ hs,hz w hs]

theorem wordTailSections_ext {x y : WordEuclidean I (t + 1)}
    (hx : ∀ w, (wordTailPositions w).card ≠ n → x w = 0)
    (hy : ∀ w, (wordTailPositions w).card ≠ n → y w = 0)
    (h : ∀ s : TailSupport I n, wordTailSection s x = wordTailSection s y) : x = y := by
  rw [← assembleTailSections_section x hx,← assembleTailSections_section y hy]
  exact congrArg assembleTailSections (funext h)

theorem assembleTailSections_matrix (A : Matrix (Fin t) (Fin t) ℂ)
    (v : TailSupport I n → WordEuclidean (Fin n) t) :
    assembleTailSections (fun s => wordEuclideanAction A (v s)) =
      wordEuclideanAction (tailMatrix A) (assembleTailSections v) := by
  apply wordTailSections_ext
  · exact assembleTailSections_apply_zero _
  · intro u hu
    rw [wordEuclideanAction_apply]
    apply sum_eq_zero
    intro w _
    by_cases h : wordTailPositions u = wordTailPositions w
    · have hw : (wordTailPositions w).card ≠ n := h ▸ hu
      rw [assembleTailSections_apply_zero _ _ hw,zero_mul]
    · rw [colourChangeKernel_tailMatrix_eq_zero A u w h,mul_zero]
  · intro s
    rw [wordTailSection_assemble,wordTailSection_matrix,wordTailSection_assemble]

end
end Foulkes.FixedScale.Parts
