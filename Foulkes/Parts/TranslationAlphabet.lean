import Foulkes.Parts.ProfileWords
import Mathlib.Algebra.MvPolynomial.Derivation

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {a t : ℕ}

abbrev TranslationAlphabet (a t : ℕ) := InnerWeights (t + 1) a
abbrev TranslationPolynomial (a t : ℕ) := MvPolynomial (TranslationAlphabet a t) ℂ

/-- A translation replaces one occurrence of a tail letter by the head letter. -/
def translationAlphabetRaise (i : Fin t) (m : TranslationAlphabet a t)
    (h : 0 < m.val i.succ) : TranslationAlphabet a t :=
  ⟨Fin.cons (m.val 0 + 1) (fun j => m.val j.succ - if j = i then 1 else 0), by
    have hc := (mem_piAntidiag.1 m.property).1
    rw [Fin.sum_univ_succ] at hc
    apply mem_piAntidiag.2
    refine ⟨?_,by simp⟩
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      have hs : (∑ j : Fin t, (m.val j.succ - if j = i then 1 else 0)) + 1 =
          ∑ j : Fin t, m.val j.succ := by
        rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ (mem_univ i), ite_eq_left rfl]
        have he : (∑ j ∈ (univ : Finset (Fin t)).erase i, (m.val j.succ - if j = i then 1 else 0)) =
            ∑ j ∈ (univ : Finset (Fin t)).erase i, m.val j.succ := by
          apply sum_congr rfl
          intro j hj
          rw [ite_eq_right (mem_erase.1 hj).1,Nat.sub_zero]
        rw [he]
        omega
      omega
    ⟩

def translationDerivation (i : Fin t) : Derivation ℂ (TranslationPolynomial a t) (TranslationPolynomial a t) :=
  mkDerivation ℂ (fun m => if h : 0 < m.val i.succ then (m.val i.succ : ℂ) • X (translationAlphabetRaise i m h)
    else 0)

theorem translationDerivation_X (i : Fin t) (m : TranslationAlphabet a t) :
    translationDerivation i (X m) =
      if h : 0 < m.val i.succ then (m.val i.succ : ℂ) • X (translationAlphabetRaise i m h) else 0 :=
  mkDerivation_X _ _ _

theorem localExponent_update_head {u : PositionColourings (Fin a) (Fin (t + 1))}
    {p : Fin a} {i : Fin t} (hp : u p = i.succ) :
    ∃ h : 0 < (localExponent u).val i.succ,
      localExponent (Function.update u p 0) = translationAlphabetRaise i (localExponent u) h := by
  have hpos : 0 < (localExponent u).val i.succ := by
    change 0 < colouringContent u i.succ
    rw [colouringContent, Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨p,hp⟩⟩
  refine ⟨hpos,Subtype.ext (funext fun j => ?_)⟩
  have hc (j : Fin (t + 1)) :
      colouringContent (Function.update u p 0) j =
        (∑ s ∈ (univ : Finset (Fin a)).erase p, if u s = j then 1 else 0) + (if (0 : Fin (t + 1)) = j then 1 else 0) := by
    rw [colouringContent_count, ← sum_erase_add _ _ (mem_univ p), Function.update_self]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro s hs
      rw [Function.update_of_ne (mem_erase.1 hs).1]
      by_cases h : u s = j <;> simp [h]
    · by_cases h : (0 : Fin (t + 1)) = j <;> simp [h]
  have hd (j : Fin (t + 1)) : colouringContent u j =
      (∑ s ∈ (univ : Finset (Fin a)).erase p, if u s = j then 1 else 0) + (if i.succ = j then 1 else 0) := by
    rw [colouringContent_count, ← sum_erase_add _ _ (mem_univ p), hp]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro s _
      by_cases h : u s = j <;> simp [h]
    · by_cases h : i.succ = j <;> simp [h]
  change colouringContent (Function.update u p 0) j =
    (Fin.cons (colouringContent u 0 + 1) (fun j => colouringContent u j.succ - if j = i then 1 else 0) :
      Fin (t + 1) → ℕ) j
  cases j using Fin.cases with
  | zero => simp [hc,hd]
  | succ j =>
    rw [Fin.cons_succ,hc,hd]
    by_cases h : i = j
    · subst j
      simp [Ne.symm (Fin.succ_ne_zero i)]
    · simp [h,Ne.symm h,Ne.symm (Fin.succ_ne_zero j)]

end
end Foulkes.FixedScale.Parts
