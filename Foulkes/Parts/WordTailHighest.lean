import Foulkes.Parts.WordTailAssemble
import Foulkes.Parts.WordWeight

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset Polynomial OAI.Problem346.FiniteCharacter OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {I : Type} [Fintype I] {t n : ℕ}

theorem tailFill_content_succ (s : TailSupport I n) (w : PositionColourings (Fin n) (Fin t)) (i : Fin t) :
    colouringContent (tailFill s w) i.succ = colouringContent w i := by
  rw [content_count,content_count]
  have hR : (∑ p ∈ s.val, if tailFill s w p = i.succ then 1 else 0) =
      ∑ p, if tailFill s w p = i.succ then 1 else 0 := by
    have he : (univ.filter (· ∈ s.val)) = s.val := by ext p; simp
    rw [← he]
    exact sum_filter_of_ne (fun p _ hp ↦ by
      by_contra hn
      exact hp (by simp [tailFill,hn,Ne.symm (Fin.succ_ne_zero i)]))
  rw [← hR]
  let _ : Fintype {p : I // p ∈ s.val} := inferInstanceAs (Fintype ↥s.val)
  rw [sum_subtype (p := fun p : I => p ∈ s.val) s.val (fun _ ↦ Iff.rfl)]
  refine (sum_congr rfl (fun p _ ↦ ?_)).trans
    (Equiv.sum_comp (tailPositionEquiv s) (fun p ↦ if w p = i then (1 : ℕ) else 0))
  simp [tailFill,p.property]

private theorem tailMatrix_shear (i j : Fin t) (c : ℂ) :
    tailMatrix (wordShear i j c) = wordShear i.succ j.succ c := by
  ext p q
  cases p using Fin.cases <;> cases q using Fin.cases
  · rw [tailMatrix_at_head,wordShear_eq_one_add_single]
    simp [Matrix.single]
  · rw [tailMatrix_at_mixed _ _ _ (by simp),wordShear_eq_one_add_single]
    simp [Matrix.single,Ne.symm (Fin.succ_ne_zero _)]
  · rw [tailMatrix_at_mixed _ _ _ (by simp),wordShear_eq_one_add_single]
    simp [Matrix.single]
  · rw [tailMatrix_at_tail,wordShear_eq_one_add_single,wordShear_eq_one_add_single]
    simp [Matrix.single,Matrix.one_apply]

theorem wordTailSection_wordLie_ne (s : TailSupport I n) {i j : Fin t} (hij : i ≠ j)
    (z : WordEuclidean I (t+1)) :
    wordTailSection s (wordLie i.succ j.succ z) = wordLie i j (wordTailSection s z) := by
  apply PiLp.ext
  intro w
  have h (c : ℂ) := congrArg (fun y : WordEuclidean (Fin n) t ↦ y w)
    (wordTailSection_matrix (wordShear i j c) s z)
  have he : shearCurve i.succ j.succ z (tailFill s w) = shearCurve i j (wordTailSection s z) w := by
    apply Polynomial.funext
    intro c
    rw [shearCurve_eval,shearCurve_eval]
    have hc := h c
    rw [tailMatrix_shear] at hc
    exact hc
  have hd := congrArg derivative he
  rw [shearCurve_derivative (fun h ↦ hij (Fin.succ_injective t h)),shearCurve_derivative hij] at hd
  have hS {k : ℕ} (u v : Fin k) : wordShear u v 0 = 1 := by
    rw [wordShear_eq_one_add_single]
    simp
  have h0 := congrArg (fun p : ℂ[X] ↦ p.eval 0) hd
  simp only [shearCurve_eval,hS,wordEuclideanAction_one] at h0
  exact h0

theorem wordTailSection_wordLie_diag (s : TailSupport I n) (i : Fin t) (z : WordEuclidean I (t+1)) :
    wordTailSection s (wordLie i.succ i.succ z) = wordLie i i (wordTailSection s z) := by
  apply PiLp.ext
  intro w
  change wordLie i.succ i.succ z (tailFill s w) = wordLie i i (wordTailSection s z) w
  rw [wordLie_diagonal_apply,wordLie_diagonal_apply,tailFill_content_succ]
  rfl

theorem wordTailSection_wordLie (s : TailSupport I n) (i j : Fin t) (z : WordEuclidean I (t+1)) :
    wordTailSection s (wordLie i.succ j.succ z) = wordLie i j (wordTailSection s z) := by
  by_cases h : i = j
  · subst j
    exact wordTailSection_wordLie_diag s i z
  · exact wordTailSection_wordLie_ne s h z

theorem wordLie_preserves_tail_degree (i j : Fin t) {z : WordEuclidean I (t+1)}
    (hz : ∀ w, (wordTailPositions w).card ≠ n → z w = 0) (w : PositionColourings I (Fin (t+1)))
    (hw : (wordTailPositions w).card ≠ n) :
    wordLie i.succ j.succ z w = 0 := by
  simp only [wordLie,LinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply,wordLieSlot_apply]
  apply sum_eq_zero
  intro p _
  by_cases h : w p = i.succ
  · rw [ite_eq_left h]
    apply hz
    have he : wordTailPositions (Function.update w p j.succ) = wordTailPositions w := by
      ext q
      by_cases hq : q = p
      · subst q
        simp [wordTailPositions,Function.update_self,h]
      · simp [wordTailPositions,Function.update_of_ne hq]
    rw [he]
    exact hw
  · rw [ite_eq_right h]

theorem assembleTailSections_wordLie (i j : Fin t) (y : TailSupport I n → WordEuclidean (Fin n) t) :
    assembleTailSections (fun s ↦ wordLie i j (y s)) = wordLie i.succ j.succ (assembleTailSections y) := by
  apply wordTailSections_ext
  · exact assembleTailSections_apply_zero _
  · exact wordLie_preserves_tail_degree i j (assembleTailSections_apply_zero _)
  · intro s
    rw [wordTailSection_assemble,wordTailSection_wordLie,wordTailSection_assemble]

end
end Foulkes.FixedScale.Parts
