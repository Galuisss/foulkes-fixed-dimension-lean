import Foulkes.Parts.TranslationAlphabet

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

noncomputable section

variable {a t : ℕ}

def translationHeadLetter (a t : ℕ) : TranslationAlphabet a t :=
  ⟨Fin.cons a (fun _ => 0),mem_piAntidiag.2 ⟨by rw [Fin.sum_univ_succ]; simp,by simp⟩⟩

def translationSingleLetter (a : ℕ) {t : ℕ} (i : Fin t) (ha : 0 < a) : TranslationAlphabet a t :=
  ⟨Fin.cons (a - 1) (fun j => if j = i then 1 else 0),mem_piAntidiag.2 ⟨by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,sum_ite_eq',mem_univ,ite_true]
    omega,by simp⟩⟩

theorem translationSingleLetter_injective (ha : 0 < a) :
    Function.Injective (fun i : Fin t => translationSingleLetter a i ha) := by
  intro i j he
  have hh := congrArg (fun m : TranslationAlphabet a t => m.val i.succ) he
  change (if i = i then 1 else 0) = (if i = j then 1 else 0) at hh
  by_contra h
  simp [h] at hh

theorem translationDerivation_head (i : Fin t) :
    translationDerivation i (X (translationHeadLetter a t)) = 0 := by
  rw [translationDerivation_X]
  simp [translationHeadLetter]

theorem translationDerivation_single (ha : 0 < a) (i j : Fin t) :
    translationDerivation i (X (translationSingleLetter a j ha)) =
      if i = j then X (translationHeadLetter a t) else 0 := by
  rw [translationDerivation_X]
  by_cases h : i = j
  · subst j
    have hm : (translationSingleLetter a i ha).val i.succ = 1 := by simp [translationSingleLetter]
    have hp : 0 < (translationSingleLetter a i ha).val i.succ := by rw [hm]; exact Nat.one_pos
    rw [dite_eq_left hp,hm,Nat.cast_one,one_smul,ite_eq_left rfl]
    congr 1
    apply Subtype.ext
    funext j
    cases j using Fin.cases with
    | zero => simp [translationAlphabetRaise,translationSingleLetter,translationHeadLetter, Nat.sub_add_cancel ha]
    | succ j => simp [translationAlphabetRaise,translationSingleLetter,translationHeadLetter]
  · simp [translationSingleLetter,h]

/-- Set the forbidden variables to zero. The result is represented on the original alphabet. -/
def translationTruncate (S : Set (TranslationAlphabet a t)) :
    TranslationPolynomial a t →ₐ[ℂ] TranslationPolynomial a t :=
  aeval (fun m => if m ∈ S then 0 else X m)

theorem translationTruncate_X (S : Set (TranslationAlphabet a t)) (m : TranslationAlphabet a t) :
    translationTruncate S (X m) = if m ∈ S then 0 else X m :=
  aeval_X _ _

def translationAllowedExponent (S : Set (TranslationAlphabet a t)) (b : TranslationAlphabet a t →₀ ℕ) :
    Prop := ∀ m ∈ S, b m = 0

theorem translationTruncate_monomial (S : Set (TranslationAlphabet a t))
    (b : TranslationAlphabet a t →₀ ℕ) (c : ℂ) :
    translationTruncate S (monomial b c) =
      if translationAllowedExponent S b then monomial b c else 0 := by
  simp only [monomial_eq, Finsupp.prod, map_mul, map_prod, map_pow, translationTruncate_X]
  by_cases h : translationAllowedExponent S b
  · rw [ite_eq_left h]
    congr 1
    · exact (aeval_C (fun m : TranslationAlphabet a t => if m ∈ S then 0 else X m) c)
    · apply prod_congr rfl
      intro m hm
      rw [ite_eq_right (fun hd => Finsupp.mem_support_iff.1 hm (h m hd))]
  · rw [ite_eq_right h]
    unfold translationAllowedExponent at h
    push Not at h
    obtain ⟨m,hm,hb⟩ := h
    have he : (if m ∈ S then (0 : TranslationPolynomial a t) else X m) ^ b m = 0 := by
      rw [ite_eq_left hm,zero_pow hb]
    rw [prod_eq_zero (Finsupp.mem_support_iff.2 hb) he,mul_zero]

theorem translationTruncate_coeff (S : Set (TranslationAlphabet a t)) (p : TranslationPolynomial a t)
    (b : TranslationAlphabet a t →₀ ℕ) :
    (translationTruncate S p).coeff b = if translationAllowedExponent S b then p.coeff b else 0 := by
  conv_lhs => rw [p.as_sum]
  simp only [map_sum,coeff_sum,translationTruncate_monomial]
  rw [sum_eq_single b]
  · by_cases hb : translationAllowedExponent S b <;> simp [hb]
  · intro d _ hd
    by_cases h : translationAllowedExponent S d <;> simp [h,hd]
  · intro hb
    have he := notMem_support_iff.1 hb
    simp [he]

theorem translationTruncate_support (S : Set (TranslationAlphabet a t)) (p : TranslationPolynomial a t) :
    (translationTruncate S p).support = p.support.filter (translationAllowedExponent S) := by
  ext b
  by_cases hb : translationAllowedExponent S b <;>
    simp [mem_support_iff,translationTruncate_coeff,hb]

theorem translationTruncate_truncate (S T : Set (TranslationAlphabet a t)) (hST : S ⊆ T)
    (p : TranslationPolynomial a t) : translationTruncate T (translationTruncate S p) = translationTruncate T p := by
  ext b
  by_cases hb : translationAllowedExponent T b
  · simp [translationTruncate_coeff,hb,show translationAllowedExponent S b from fun m hm => hb m (hST hm)]
  · simp [translationTruncate_coeff,hb]

theorem translationTruncate_fixed (S : Set (TranslationAlphabet a t)) (p : TranslationPolynomial a t) :
    translationTruncate S p = p ↔ ∀ b ∈ p.support, translationAllowedExponent S b := by
  constructor
  · intro h b hb
    rw [← h,translationTruncate_support] at hb
    exact (mem_filter.1 hb).2
  · intro h
    ext b
    rw [translationTruncate_coeff]
    by_cases hb : b ∈ p.support
    · rw [ite_eq_left (h b hb)]
    · rw [notMem_support_iff.1 hb]; simp

theorem translationTruncate_derivation (S : Set (TranslationAlphabet a t))
    (i : Fin t) (hS : ∀ m ∈ S, translationTruncate S (translationDerivation i (X m)) = 0)
    (p : TranslationPolynomial a t) :
    translationTruncate S (translationDerivation i (translationTruncate S p)) =
      translationTruncate S (translationDerivation i p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [translationTruncate,derivation_C]
  | add p g hp hg => simp only [map_add,hp,hg]
  | mul_X p m hp =>
    rw [map_mul,Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul,map_mul,
      Derivation.leibniz,map_add,smul_eq_mul,smul_eq_mul,map_mul,map_mul,
      translationTruncate_truncate S S (fun _ h => h),hp,translationTruncate_X]
    by_cases hm : m ∈ S
    · simp [hm,hS m hm]
    · simp [hm,translationTruncate_X]

end
end Foulkes.FixedScale.Parts
