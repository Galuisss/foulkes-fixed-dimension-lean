import Foulkes.Parts.WordTranslationSpaces
import Foulkes.Parts.WordTranslationVanishing
import Foulkes.Parts.TranslationExactness
import Mathlib.Analysis.InnerProductSpace.Subspace

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical InnerProductSpace
open Finset OAI.Problem346.FiniteCharacter

noncomputable section

variable {I : Type} [Fintype I] {t q : ℕ}

theorem wordTranslation_tail_content_of_diag {μ : Fin t → ℕ} {z : WordTranslationVectors I t}
    (hDiag : ∀ i, totalTailOperator wordTailAction i i z = (μ i : ℂ) • z)
    (s : Finset (Fin t)) (w : PositionColourings I (Fin (t + 1))) (hw : z s w ≠ 0) (i : Fin t) :
    colouringContent w i.succ + (if i ∈ s then 1 else 0) = μ i := by
  have h := congrArg (fun v : WordTranslationVectors I t => v s w) (hDiag i)
  simp only [totalTailOperator, LinearMap.add_apply, Module.End.mul_apply, PiLp.add_apply,
    PiLp.smul_apply, exteriorCoeffAction_apply, exteriorCreate_contract_diag_apply,
    wordTailAction, wordLie_diagonal_apply] at h
  by_cases hi : i ∈ s
  · have hm : (colouringContent w i.succ : ℂ) * z s w + z s w = (μ i : ℂ) * z s w := by
      simpa only [hi, ite_true, smul_eq_mul] using h
    have heq : (colouringContent w i.succ : ℂ) + 1 = (μ i : ℂ) := by
      apply mul_right_cancel₀ hw
      rw [add_mul, one_mul, hm]
    rw [ite_eq_left hi]
    exact_mod_cast heq
  · have hm : (colouringContent w i.succ : ℂ) * z s w = (μ i : ℂ) * z s w := by
      simpa only [hi, ite_false, PiLp.zero_apply, add_zero, smul_eq_mul] using h
    have heq := mul_right_cancel₀ hw hm
    simp only [hi, ite_false, Nat.add_zero]
    exact Nat.cast_injective (R := ℂ) heq

theorem wordTranslation_tail_content {G : Subgroup (Equiv.Perm I)} {μ : Fin t → ℕ}
    {z : WordTranslationVectors I t} (hz : z ∈ wordTranslationSpace G μ q)
    (s : Finset (Fin t)) (w : PositionColourings I (Fin (t + 1))) (hw : z s w ≠ 0) (i : Fin t) :
    colouringContent w i.succ + (if i ∈ s then 1 else 0) = μ i :=
  wordTranslation_tail_content_of_diag hz.2.1 s w hw i

theorem wordTranslation_tail_total_of_diag {μ : Fin t → ℕ} {z : WordTranslationVectors I t}
    (hGrade : ∀ s : Finset (Fin t), s.card ≠ q → z s = 0)
    (hDiag : ∀ i, totalTailOperator wordTailAction i i z = (μ i : ℂ) • z)
    (s : Finset (Fin t)) (w : PositionColourings I (Fin (t + 1))) (hw : z s w ≠ 0) :
    (∑ i : Fin t, colouringContent w i.succ) + q = ∑ i, μ i := by
  have hs : s.card = q := by
    by_contra h
    exact hw (congrArg (fun v : WordEuclidean I (t + 1) => v w) (hGrade s h))
  have he : (∑ i : Fin t, (colouringContent w i.succ + (if i ∈ s then 1 else 0))) = ∑ i, μ i :=
    sum_congr rfl (fun i _ => wordTranslation_tail_content_of_diag hDiag s w hw i)
  rw [sum_add_distrib] at he
  have hCount : (∑ i : Fin t, if i ∈ s then (1 : ℕ) else 0) = q := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const]
    simpa using hs
  rwa [hCount] at he

theorem wordTranslation_head_content_of_diag {μ : Fin t → ℕ} {z : WordTranslationVectors I t}
    (hGrade : ∀ s : Finset (Fin t), s.card ≠ q → z s = 0)
    (hDiag : ∀ i, totalTailOperator wordTailAction i i z = (μ i : ℂ) • z)
    (s : Finset (Fin t)) (w : PositionColourings I (Fin (t + 1))) (hw : z s w ≠ 0) :
    colouringContent w 0 = Fintype.card I + q - ∑ i, μ i := by
  have he := wordTranslation_tail_total_of_diag hGrade hDiag s w hw
  have hTotal := colouringContent_total w
  rw [Fin.sum_univ_succ] at hTotal
  omega

theorem wordTranslation_head_content {G : Subgroup (Equiv.Perm I)} {μ : Fin t → ℕ}
    {z : WordTranslationVectors I t} (hz : z ∈ wordTranslationSpace G μ q)
    (s : Finset (Fin t)) (w : PositionColourings I (Fin (t + 1))) (hw : z s w ≠ 0) :
    colouringContent w 0 = Fintype.card I + q - ∑ i, μ i :=
  wordTranslation_head_content_of_diag hz.1 hz.2.1 s w hw

def wordTranslationMap (G : Subgroup (Equiv.Perm I)) (μ : Fin t → ℕ) (q : ℕ) :
    ↥(wordTranslationSpace G μ q) →ₗ[ℂ] ↥(wordTranslationSpace G μ (q + 1)) :=
  wordTranslationD.restrict (fun _ hz => wordTranslationD_mem hz)

/-- Positive-degree translation cohomology vanishes on the highest tail vectors
in a position-invariant word module with enough head content. -/
theorem wordTranslation_exact (G : Subgroup (Equiv.Perm I)) (μ : Fin t → ℕ) (q : ℕ)
    (hRoom : ∀ i, μ i + ∑ j, μ j ≤ Fintype.card I) :
    (wordTranslationMap G μ q).range = (wordTranslationMap G μ (q + 1)).ker := by
  unfold wordTranslationMap
  refine linear_exact_restrict_of_harmonic_eq_zero (wordTranslationD (I := I) (t := t))
    (wordTranslationSpace G μ q) (wordTranslationSpace G μ (q + 1))
    (wordTranslationSpace G μ (q + 2)) _ _
    wordTranslationD_sq_zero ?_ ?_
  · rw [wordTranslationD_adjoint]
    exact fun _ hz => wordTranslationDAdj_mem hz
  · rw [wordTranslationD_adjoint]
    intro z hz hc ha
    let head := Fintype.card I + (q + 1) - ∑ i, μ i
    have hDom (i : Fin t) : μ i ≤ head := by
      have := hRoom i
      dsimp only [head]
      omega
    exact wordTranslation_harmonic_eq_zero z (Nat.succ_pos q) hz.1 head μ hDom
      (fun s w hw => ⟨wordTranslation_head_content hz s w hw, wordTranslation_tail_content hz s w hw⟩)
      (fun i j h => hz.2.2.1 i j h) hc ha

end
end Foulkes.FixedScale.Parts
