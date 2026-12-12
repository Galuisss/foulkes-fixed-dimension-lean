import Foulkes.Parts.TranslationCutComplex
import Foulkes.Parts.TranslationLinearQuotients

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial

noncomputable section

variable {a t v q : ℕ}

def mulCochainVariable (c : TranslationAlphabet a t) (y : TranslationPolynomialCochains a t) :
    TranslationPolynomialCochains a t :=
  fun s => y s * X c

theorem mulCochainVariable_eq_zero (c : TranslationAlphabet a t) (y : TranslationPolynomialCochains a t)
    (h : mulCochainVariable c y = 0) : y = 0 := by
  funext s
  have hs : y s * X c = 0 := congrFun h s
  exact (mul_eq_zero.1 hs).resolve_right (X_ne_zero _)

theorem cochainTruncate_mulCochainVariable (S : Set (TranslationAlphabet a t)) (c : TranslationAlphabet a t)
    (y : TranslationPolynomialCochains a t) :
    cochainTruncate S (mulCochainVariable c y) =
      if c ∈ S then 0 else mulCochainVariable c (cochainTruncate S y) := by
  by_cases hc : c ∈ S
  · rw [ite_eq_left hc]
    funext s
    simp [cochainTruncate,mulCochainVariable,translationTruncate_X,hc]
  · rw [ite_eq_right hc]
    funext s
    simp [cochainTruncate,mulCochainVariable,translationTruncate_X,hc]

theorem cutTranslationD_mulCochainVariable (S : Set (TranslationAlphabet a t)) (c : TranslationAlphabet a t)
    (hc : c ∉ S) (hD : ∀ i, translationTruncate S (translationDerivation i (X c)) = 0)
    (y : TranslationPolynomialCochains a t) :
    cutTranslationD S (mulCochainVariable c y) = mulCochainVariable c (cutTranslationD S y) := by
  funext s
  unfold cutTranslationD cochainTruncate polynomialTranslationD mulCochainVariable
  simp only [map_sum,map_smul,sum_mul,Derivation.leibniz,smul_eq_mul,map_add,map_mul,hD,
    mul_zero,zero_add,translationTruncate_X, hc,ite_false,smul_mul_assoc]
  apply sum_congr rfl
  intro i _
  rw [mul_comm (X c)]

theorem translationExponentContent_add (b d : TranslationAlphabet a t →₀ ℕ) (i : Fin (t + 1)) :
    translationExponentContent (b + d) i = translationExponentContent b i + translationExponentContent d i := by
  let L : (TranslationAlphabet a t →₀ ℕ) →+ ℕ := Finsupp.liftAddHom (fun c => AddMonoidHom.mulRight (c.val i))
  exact map_add L b d

private theorem translationExponentContent_single (c : TranslationAlphabet a t) (i : Fin (t + 1)) :
    translationExponentContent (Finsupp.single c 1) i = c.val i := by
  simp [translationExponentContent]

private theorem translationExponentContent_add_single (b : TranslationAlphabet a t →₀ ℕ)
    (c : TranslationAlphabet a t) (i : Fin (t + 1)) :
    translationExponentContent (b + Finsupp.single c 1) i = translationExponentContent b i + c.val i := by
  rw [translationExponentContent_add,translationExponentContent_single]

theorem mulCochainVariable_weight (S : Set (TranslationAlphabet a t)) (c : TranslationAlphabet a t)
    (hc : c ∉ S) {y : TranslationPolynomialCochains a t} {μ ν : Fin t → ℕ}
    (hy : IsCutTranslationWeight S y v q ν) (hμ : ∀ i, ν i + c.val i.succ = μ i) :
    IsCutTranslationWeight S (mulCochainVariable c y) (v + 1) q μ := by
  refine ⟨⟨fun s hs => by rw [mulCochainVariable,hy.1.1 s hs,zero_mul],?_⟩,?_⟩
  · intro s b hb
    change b ∈ (y s * monomial (Finsupp.single c 1) 1).support at hb
    obtain ⟨d,hd,rfl⟩ := support_mul_monomial_one.1 hb
    have he := hy.1.2 s d hd
    refine ⟨by rw [map_add,he.1]; simp [Finsupp.degree_apply],?_⟩
    intro i
    rw [translationExponentContent_add_single,add_right_comm,he.2,hμ]
  · rw [cochainTruncate_mulCochainVariable,ite_eq_right hc,hy.2]

private theorem exists_divide_variable (S : Set (TranslationAlphabet a t)) (c : TranslationAlphabet a t)
    (p : TranslationPolynomial a t) (hS : translationTruncate S p = p)
    (hT : translationTruncate (insert c S) p = 0) :
    ∃ d : TranslationPolynomial a t, d * X c = p := by
  have hDiv (b : TranslationAlphabet a t →₀ ℕ) (hb : b ∈ p.support) : b c ≠ 0 := by
    intro hz
    have hAllowed := (translationTruncate_fixed S p).1 hS b hb
    have hA : translationAllowedExponent (insert c S) b := fun m hm => by
      rcases Set.mem_insert_iff.1 hm with rfl | hs
      · exact hz
      · exact hAllowed m hs
    have he := congrArg (fun p : TranslationPolynomial a t => p.coeff b) hT
    rw [translationTruncate_coeff,ite_eq_left hA,AddMonoidAlgebra.coeff_zero] at he
    exact (mem_support_iff.1 hb) he
  refine ⟨∑ b ∈ p.support, monomial (b - Finsupp.single c 1) (p.coeff b),?_⟩
  rw [sum_mul]
  conv_rhs => rw [p.as_sum]
  apply sum_congr rfl
  intro b hb
  rw [X,monomial_mul_monomial,mul_one,tsub_add_cancel_of_le]
  rw [Finsupp.single_le_iff,Nat.one_le_iff_ne_zero]
  exact hDiv b hb

theorem exists_divide_cutCochain (S : Set (TranslationAlphabet a t)) (c : TranslationAlphabet a t)
    (p : TranslationPolynomialCochains a t) (hS : cochainTruncate S p = p)
    (hT : cochainTruncate (insert c S) p = 0) :
    ∃ y, mulCochainVariable c y = p := by
  have he (s : Finset (Fin t)) := exists_divide_variable S c (p s) (congrFun hS s) (congrFun hT s)
  choose z hz using he
  exact ⟨z,funext hz⟩

theorem divide_cutCochain_weight (S : Set (TranslationAlphabet a t)) (c : TranslationAlphabet a t)
    {p y : TranslationPolynomialCochains a t} {μ : Fin t → ℕ}
    (h : mulCochainVariable c y = p) (hp : IsCutTranslationWeight S p (v + 1) q μ) :
    IsCutTranslationWeight S y v q (fun i => μ i - c.val i.succ) := by
  have hs (s : Finset (Fin t)) (b : TranslationAlphabet a t →₀ ℕ) (hb : b ∈ (y s).support) :
      b + Finsupp.single c 1 ∈ (p s).support := by
    rw [← h]
    exact support_mul_monomial_one.2 ⟨b,hb,rfl⟩
  refine ⟨⟨fun s hs' => ?_,?_⟩,?_⟩
  · have he : y s * X c = 0 := (congrFun h s).trans (hp.1.1 s hs')
    exact (mul_eq_zero.1 he).resolve_right (X_ne_zero _)
  · intro s b hb
    have he := hp.1.2 s _ (hs s b hb)
    rw [map_add] at he
    refine ⟨?_,?_⟩
    · simpa [Finsupp.degree_apply] using he.1
    · intro i
      have he' := he.2 i
      rw [translationExponentContent_add_single,add_right_comm] at he'
      exact Nat.eq_sub_of_add_eq he'
  · funext s
    apply (translationTruncate_fixed S (y s)).2
    intro b hb m hm
    have he := (translationTruncate_fixed S (p s)).1 (congrFun hp.2 s) _ (hs s b hb) m hm
    rw [Finsupp.add_apply] at he
    omega

theorem divide_cutCochain_weight_le (S : Set (TranslationAlphabet a t)) (c : TranslationAlphabet a t)
    {p y : TranslationPolynomialCochains a t} {μ : Fin t → ℕ} (h : mulCochainVariable c y = p)
    (hp : IsCutTranslationWeight S p (v + 1) q μ) (hy : y ≠ 0) : ∀ i, c.val i.succ ≤ μ i := by
  obtain ⟨s,hs⟩ : ∃ s, y s ≠ 0 := by
    by_contra! h0
    exact hy (funext h0)
  obtain ⟨b,hb⟩ := (Finset.nonempty_iff_ne_empty.2 (fun he => hs (support_eq_empty.1 he)))
  have hbs : b + Finsupp.single c 1 ∈ (p s).support := by
    rw [← h]
    exact support_mul_monomial_one.2 ⟨b,hb,rfl⟩
  intro i
  have he := (hp.1.2 s _ hbs).2 i
  rw [translationExponentContent_add_single] at he
  omega

end
end Foulkes.FixedScale.Parts
