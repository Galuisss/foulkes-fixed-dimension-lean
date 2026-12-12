import Foulkes.Parts.TranslationLinearQuotients
import Foulkes.Parts.TranslationTruncate
import Mathlib.Algebra.MonoidAlgebra.Module

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial

noncomputable section

variable {σ R : Type*} [CommRing R]

def exponentIdeal (G : Set (σ →₀ ℕ)) : Ideal (MvPolynomial σ R) :=
  Ideal.span ((fun s => monomial s (1 : R)) '' G)

theorem mem_exponentIdeal (G : Set (σ →₀ ℕ)) (p : MvPolynomial σ R) :
    p ∈ (exponentIdeal G : Ideal (MvPolynomial σ R)) ↔
      ∀ b ∈ p.support, ∃ d ∈ G, d ≤ b :=
  mem_ideal_span_monomial_image

/-- The coefficient projection away from a monomial ideal. -/
def exponentIdealProject (G : Set (σ →₀ ℕ)) (p : MvPolynomial σ R) : MvPolynomial σ R :=
  (AddMonoidAlgebra.coeffLinearEquiv R).symm
    (((AddMonoidAlgebra.coeffLinearEquiv R) p).filter (fun b => ¬∃ d ∈ G, d ≤ b))

theorem exponentIdealProject_coeff (G : Set (σ →₀ ℕ)) (p : MvPolynomial σ R) (b : σ →₀ ℕ) :
    (exponentIdealProject G p).coeff b = if ∃ d ∈ G, d ≤ b then 0 else p.coeff b := by
  change (if ¬∃ d ∈ G, d ≤ b then p.coeff b else 0) = _
  by_cases h : ∃ d ∈ G, d ≤ b <;> simp [h]

theorem exponentIdealProject_support (G : Set (σ →₀ ℕ)) (p : MvPolynomial σ R) :
    (exponentIdealProject G p).support = p.support.filter (fun b => ¬∃ d ∈ G, d ≤ b) := by
  ext b
  simp only [mem_filter,mem_support_iff,exponentIdealProject_coeff]
  by_cases h : ∃ d ∈ G, d ≤ b <;>
    simp only [h,ite_true,ite_false,not_true_eq_false,not_false_eq_true,ne_eq,and_true,
      and_false]

theorem exponentIdealProject_eq_zero (G : Set (σ →₀ ℕ)) (p : MvPolynomial σ R) :
    exponentIdealProject G p = 0 ↔ p ∈ (exponentIdeal G : Ideal (MvPolynomial σ R)) := by
  rw [mem_exponentIdeal]
  constructor
  · intro h b hb
    by_contra hG
    have he := congrArg (fun p : MvPolynomial σ R => p.coeff b) h
    rw [exponentIdealProject_coeff,ite_eq_right hG,AddMonoidAlgebra.coeff_zero] at he
    exact mem_support_iff.1 hb he
  · intro h
    ext b
    by_cases hb : b ∈ p.support
    · rw [exponentIdealProject_coeff,ite_eq_left (h b hb),AddMonoidAlgebra.coeff_zero]
      rfl
    · simp [exponentIdealProject_coeff, notMem_support_iff.1 hb]

theorem exponentIdealProject_sub (G : Set (σ →₀ ℕ)) (p q : MvPolynomial σ R) :
    exponentIdealProject G (p - q) = exponentIdealProject G p - exponentIdealProject G q := by
  ext b
  by_cases h : ∃ d ∈ G, d ≤ b <;> simp [exponentIdealProject_coeff,h]

theorem sub_exponentIdealProject_mem (G : Set (σ →₀ ℕ)) (p : MvPolynomial σ R) :
    p - exponentIdealProject G p ∈ (exponentIdeal G : Ideal (MvPolynomial σ R)) := by
  rw [mem_exponentIdeal]
  intro b hb
  by_contra h
  have hCoeff := mem_support_iff.1 hb
  rw [coeff_sub,exponentIdealProject_coeff,ite_eq_right h,sub_self] at hCoeff
  exact hCoeff rfl

theorem exponentIdealProject_insert_support (G : Set (σ →₀ ℕ)) (m : σ →₀ ℕ) (p : MvPolynomial σ R)
    (hp : p ∈ (exponentIdeal (insert m G) : Ideal (MvPolynomial σ R))) :
    ∀ b ∈ (exponentIdealProject G p).support, m ≤ b := by
  intro b hb
  rw [exponentIdealProject_support] at hb
  obtain ⟨n,hn,hnb⟩ := mem_exponentIdeal (insert m G) p |>.1 hp b (mem_filter.1 hb).1
  rcases Set.mem_insert_iff.1 hn with rfl | hn
  · exact hnb
  · exact False.elim ((mem_filter.1 hb).2 ⟨n,hn,hnb⟩)

theorem exists_divide_monomial_of_support (m : σ →₀ ℕ) (p : MvPolynomial σ R)
    (h : ∀ b ∈ p.support, m ≤ b) : ∃ q, q * monomial m 1 = p := by
  refine ⟨∑ b ∈ p.support, monomial (b - m) (p.coeff b),?_⟩
  rw [sum_mul]
  conv_rhs => rw [p.as_sum]
  apply sum_congr rfl
  intro b hb
  rw [monomial_mul_monomial,mul_one,tsub_add_cancel_of_le (h b hb)]

variable {a t : ℕ}

theorem translationTruncate_mem_exponentIdeal (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) {p : TranslationPolynomial a t}
    (hp : p ∈ (exponentIdeal G : Ideal (TranslationPolynomial a t))) :
    translationTruncate S p ∈ (exponentIdeal G : Ideal (TranslationPolynomial a t)) := by
  rw [mem_exponentIdeal] at hp ⊢
  intro b hb
  rw [translationTruncate_support] at hb
  exact hp b (mem_filter.1 hb).1

theorem translationTruncate_eq_zero_iff_mem (S : Set (TranslationAlphabet a t))
    (p : TranslationPolynomial a t) :
    translationTruncate S p = 0 ↔ p ∈ Ideal.span (X '' S) := by
  rw [mem_ideal_span_X_image]
  constructor
  · intro h b hb
    by_contra! he
    have hz := congrArg (fun p : TranslationPolynomial a t => p.coeff b) h
    have he' : translationAllowedExponent S b := he
    rw [translationTruncate_coeff,ite_eq_left he',AddMonoidAlgebra.coeff_zero] at hz
    exact mem_support_iff.1 hb hz
  · intro h
    ext b
    by_cases hb : b ∈ p.support
    · obtain ⟨m,hm,hb'⟩ := h b hb
      rw [translationTruncate_coeff,ite_eq_right (fun he => hb' (he m hm)),AddMonoidAlgebra.coeff_zero]
      rfl
    · simp [translationTruncate_coeff,notMem_support_iff.1 hb]

theorem translationTruncate_union_eq_zero {S C : Set (TranslationAlphabet a t)}
    {p : TranslationPolynomial a t} (hS : translationTruncate S p = p)
    (hT : translationTruncate (S ∪ C) p = 0) :
    p ∈ Ideal.span (X '' C) := by
  have hm := (translationTruncate_eq_zero_iff_mem _ p).1 hT
  rw [mem_ideal_span_X_image] at hm ⊢
  intro b hb
  obtain ⟨m,hm,he⟩ := hm b hb
  rcases hm with hm | hm
  · exact (he ((translationTruncate_fixed _ _).1 hS b hb m hm)).elim
  · exact ⟨m,hm,he⟩

theorem translationTruncate_exponentIdealProject (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (p : TranslationPolynomial a t) :
    translationTruncate S (exponentIdealProject G p) =
      exponentIdealProject G (translationTruncate S p) := by
  ext b
  by_cases hA : translationAllowedExponent S b <;> by_cases hG : ∃ d ∈ G, d ≤ b <;>
    simp [translationTruncate_coeff,exponentIdealProject_coeff,hA,hG]

theorem translationDerivation_mem_exponentIdeal (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (i : Fin t)
    (hG : ∀ m ∈ G, translationTruncate S (translationDerivation i (monomial m 1)) = 0)
    {p : TranslationPolynomial a t} (hp : p ∈ (exponentIdeal G : Ideal (TranslationPolynomial a t))) :
    translationTruncate S (translationDerivation i p) ∈ (exponentIdeal G : Ideal (TranslationPolynomial a t)) := by
  let P := exponentIdeal (R := ℂ) G
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m,hm,rfl⟩ := hx
    rw [hG m hm]
    exact P.zero_mem
  | zero => simp
  | add x y hx hy hx' hy' =>
    rw [map_add,map_add]
    exact P.add_mem hx' hy'
  | smul r x hx hx' =>
    rw [smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
    exact P.add_mem (P.mul_mem_left _ hx')
      (P.mul_mem_right _ (translationTruncate_mem_exponentIdeal S G hx))

end
end Foulkes.FixedScale.Parts
