import Foulkes.Parts.TranslationTruncate
import Foulkes.Parts.PartIndex

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset Foulkes.Finite

noncomputable section

variable {a t : ℕ}

def translationTailExponent (m : TranslationAlphabet a t) : Fin t →₀ ℕ :=
  stripExponent (fun i => m.val i.succ)

theorem translationTailExponent_degree (m : TranslationAlphabet a t) :
    (translationTailExponent m).degree = ∑ i : Fin t, m.val i.succ := by
  simp [translationTailExponent,Finsupp.degree_eq_sum,stripExponent_apply]

theorem translationTailExponent_head_add (m : TranslationAlphabet a t) :
    m.val 0 + (translationTailExponent m).degree = a := by
  rw [translationTailExponent_degree, ← Fin.sum_univ_succ]
  exact (mem_piAntidiag.1 m.property).1

/-- Forgetting the head exponent identifies the alphabet of degree a with
tail monomials of degree at most a. -/
def translationTailAlphabet (a t : ℕ) : TranslationAlphabet a t ≃ PartIndex t 0 a where
  toFun m := ⟨translationTailExponent m,Nat.zero_le _,(Nat.le_add_left _ _).trans_eq
    (translationTailExponent_head_add m)⟩
  invFun b := ⟨Fin.cons (a - b.val.degree) b.val,mem_piAntidiag.2 ⟨by
    rw [Fin.sum_univ_succ,Fin.cons_zero]
    simp only [Fin.cons_succ, ← Finsupp.degree_eq_sum]
    exact Nat.sub_add_cancel b.property.2,by simp⟩⟩
  left_inv m := by
    apply Subtype.ext
    funext j
    cases j using Fin.cases with
    | zero =>
      change a - (translationTailExponent m).degree = m.val 0
      exact (Nat.eq_sub_of_add_eq (translationTailExponent_head_add m)).symm
    | succ j =>
      change translationTailExponent m j = m.val j.succ
      exact stripExponent_apply _ _
  right_inv b := by
    apply Subtype.ext
    ext j
    exact stripExponent_apply _ _

theorem translationTailExponent_head (a t : ℕ) :
    translationTailExponent (translationHeadLetter a t) = 0 := by
  ext i
  simp [translationTailExponent,translationHeadLetter,stripExponent_apply]

theorem translationTailExponent_single (ha : 0 < a) (i : Fin t) :
    translationTailExponent (translationSingleLetter a i ha) = Finsupp.single i 1 := by
  ext j
  simp only [translationTailExponent,translationSingleLetter,stripExponent_apply,Fin.cons_succ,Finsupp.single_apply]
  by_cases h : i = j
  · subst j; simp
  · simp [h,Ne.symm h]

theorem translationTailExponent_degree_zero_iff (m : TranslationAlphabet a t) :
    (translationTailExponent m).degree = 0 ↔ m = translationHeadLetter a t := by
  constructor
  · intro h
    apply (translationTailAlphabet a t).injective
    apply Subtype.ext
    change translationTailExponent m = translationTailExponent (translationHeadLetter a t)
    rw [translationTailExponent_head]
    exact (Finsupp.degree_eq_zero_iff _).1 h
  · rintro rfl
    simp [translationTailExponent_head]

theorem translationTailExponent_degree_one_iff (ha : 0 < a) (m : TranslationAlphabet a t) :
    (translationTailExponent m).degree = 1 ↔ ∃ i : Fin t, m = translationSingleLetter a i ha := by
  constructor
  · intro h
    have he : ∃ i : Fin t, translationTailExponent m i ≠ 0 := by
      by_contra! hzero
      have hz : translationTailExponent m = 0 := Finsupp.ext hzero
      simp [hz] at h
    obtain ⟨i,hi⟩ := he
    let b := translationTailExponent m
    have hb : Finsupp.single i 1 ≤ b := by
      rw [Finsupp.single_le_iff,Nat.one_le_iff_ne_zero]
      exact hi
    have hEq : Finsupp.single i 1 = b := by
      apply le_antisymm hb
      by_contra hle
      obtain ⟨j,hj⟩ : ∃ j, Finsupp.single i 1 j < b j := by
        by_contra! h
        exact hle (Finsupp.le_def.2 h)
      have hd := sum_lt_sum (fun j (_ : j ∈ (univ : Finset (Fin t))) => Finsupp.le_def.1 hb j)
        ⟨j,mem_univ j,hj⟩
      rw [← Finsupp.degree_eq_sum,← Finsupp.degree_eq_sum] at hd
      simp [b,h,Finsupp.degree_apply] at hd
    refine ⟨i,?_⟩
    apply (translationTailAlphabet a t).injective
    apply Subtype.ext
    exact hEq.symm.trans (translationTailExponent_single ha i).symm
  · rintro ⟨i,rfl⟩
    simp [translationTailExponent_single,Finsupp.degree_apply]

end
end Foulkes.FixedScale.Parts
