import Foulkes.Parts.WordLie
import Foulkes.Parts.TranslationVanishing

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset OAI.Problem346.FiniteCharacter

noncomputable section

variable {I : Type} [Fintype I] {t q : ℕ}

private theorem exteriorExchange_conditions {i j : Fin t} {s u : ExteriorLabel t q}
    (h : exteriorExchange i j s u ≠ 0) :
    j ∈ s.val ∧ i ∈ u.val ∧ s.val.erase j = u.val.erase i := by
  by_contra hf
  exact h (by simp [exteriorExchange, hf])

private theorem exteriorExchange_unique {i j : Fin t} {s s' u : ExteriorLabel t q}
    (hs : exteriorExchange i j s u ≠ 0) (hs' : exteriorExchange i j s' u ≠ 0) : s = s' := by
  obtain ⟨hi,_,he⟩ := exteriorExchange_conditions hs
  obtain ⟨hi',_,he'⟩ := exteriorExchange_conditions hs'
  apply Subtype.ext
  rw [← insert_erase hi, ← insert_erase hi', he, he']

/-- In positive exterior degree, a closed and coclosed highest word is zero
when its head content dominates the total content of every tail color. -/
theorem wordTranslation_harmonic_eq_zero (z : ExteriorVectors t (WordEuclidean I (t + 1)))
    (hq : 0 < q) (hGrade : ∀ s : Finset (Fin t), s.card ≠ q → z s = 0)
    (head : ℕ) (μ : Fin t → ℕ) (hDom : ∀ i, μ i ≤ head)
    (hWeight : ∀ s w, z s w ≠ 0 → colouringContent w 0 = head ∧
      ∀ i : Fin t, colouringContent w i.succ + (if i ∈ s then 1 else 0) = μ i)
    (hHighest : ∀ i j : Fin t, j < i →
      exteriorCoeffAction (wordLie j.succ i.succ) z + exteriorCreate j (exteriorContract i z) = 0)
    (hClosed : translationDifferential (fun i => wordLie 0 i.succ) z = 0)
    (hCoclosed : translationCodifferential (fun i => wordLie i.succ 0) z = 0) :
    z = 0 := by
  let R : Fin t → Module.End ℂ (WordEuclidean I (t + 1)) := fun i => wordLie 0 i.succ
  let L : Fin t → Module.End ℂ (WordEuclidean I (t + 1)) := fun i => wordLie i.succ 0
  let E : Fin t → Fin t → Module.End ℂ (WordEuclidean I (t + 1)) := fun i j => wordLie i.succ j.succ
  let H : Module.End ℂ (WordEuclidean I (t + 1)) := wordLie 0 0
  have hLie (i j : Fin t) : R i * L j - L j * R i = (if i = j then H else 0) - E j i := by
    change wordLie 0 i.succ * wordLie j.succ 0 - wordLie j.succ 0 * wordLie 0 i.succ =
      (if i = j then wordLie 0 0 else 0) - wordLie j.succ i.succ
    rw [wordLie_commutator]
    simp
  have hHead (s : Finset (Fin t)) : H (z s) = ((head : ℝ) : ℂ) • z s := by
    apply PiLp.ext
    intro w
    change wordLie 0 0 (z s) w = (head : ℂ) * z s w
    rw [wordLie_diagonal_apply]
    by_cases hw : z s w = 0
    · rw [hw, mul_zero, mul_zero]
    · rw [(hWeight s w hw).1]
  have hDiag (i : Fin t) (s : ExteriorLabel t q) (hi : i ∈ s.val) :
      E i i (z s.val) = ((μ i : ℂ) - 1) • z s.val := by
    apply PiLp.ext
    intro w
    change wordLie i.succ i.succ (z s.val) w = ((μ i : ℂ) - 1) * z s.val w
    rw [wordLie_diagonal_apply]
    by_cases hw : z s.val w = 0
    · rw [hw, mul_zero, mul_zero]
    · have he := (hWeight s.val w hw).2 i
      rw [ite_eq_left hi] at he
      have he' : (colouringContent w i.succ : ℂ) + 1 = (μ i : ℂ) := by exact_mod_cast he
      rw [eq_sub_of_add_eq he']
  have hHigh (i j : Fin t) (h : j < i) (s u : ExteriorLabel t q) (he : exteriorExchange i j s u ≠ 0) :
      E j i (z s.val) = -(exteriorExchange i j s u : ℂ) • z u.val := by
    have hz := congrArg (fun v : ExteriorVectors t (WordEuclidean I (t + 1)) => v s.val) (hHighest i j h)
    change E j i (z s.val) + exteriorCreate j (exteriorContract i z) s.val = 0 at hz
    rw [exteriorCreate_contract_apply, sum_eq_single u] at hz
    · rw [exteriorExchange_symm j i u s] at hz
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hz
    · intro u' _ hu'
      have hZero : exteriorExchange j i u' s = 0 := by
        by_contra h'
        have hu : exteriorExchange j i u s ≠ 0 := by rwa [exteriorExchange_symm j i u s]
        exact hu' (exteriorExchange_unique h' hu)
      simp [hZero]
    · simp
  exact translation_harmonic_eq_zero R L H E hLie (fun i => wordLie_adjoint _ _)
    (fun i j => wordLie_adjoint _ _) z hq hGrade head hHead μ head hDom
    (sub_lt_self _ zero_lt_one) hDiag hHigh hClosed hCoclosed

end
end Foulkes.FixedScale.Parts
