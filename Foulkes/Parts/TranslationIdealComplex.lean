import Foulkes.Parts.TranslationCutVanishing
import Foulkes.Parts.TranslationMonomialIdeal

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial

noncomputable section

variable {a t v q : ℕ}

def InTranslationIdeal (G : Set (TranslationAlphabet a t →₀ ℕ))
    (p : TranslationPolynomialCochains a t) : Prop :=
  ∀ s, p s ∈ (exponentIdeal G : Ideal (TranslationPolynomial a t))

def IsTranslationIdealStable (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) : Prop :=
  ∀ i, ∀ m ∈ G, translationTruncate S (translationDerivation i (monomial m 1)) = 0

theorem cutTranslationD_mem_ideal (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (hG : IsTranslationIdealStable S G)
    {p : TranslationPolynomialCochains a t} (hp : InTranslationIdeal G p) :
    InTranslationIdeal G (cutTranslationD S p) := by
  intro s
  simp only [cutTranslationD,cochainTruncate,polynomialTranslationD,map_sum,map_smul]
  apply Submodule.sum_mem
  intro i _
  exact (exponentIdeal G : Ideal (TranslationPolynomial a t)).smul_of_tower_mem _
    (translationDerivation_mem_exponentIdeal S G i (hG i) (hp (s.erase i)))

def mulCochainMonomial (m : TranslationAlphabet a t →₀ ℕ) (p : TranslationPolynomialCochains a t) :
    TranslationPolynomialCochains a t :=
  fun s => p s * monomial m 1

theorem cutTranslationD_mulCochainMonomial (S : Set (TranslationAlphabet a t))
    (m : TranslationAlphabet a t →₀ ℕ) (hM : translationAllowedExponent S m)
    (hD : ∀ i, translationTruncate S (translationDerivation i (monomial m 1)) = 0)
    (p : TranslationPolynomialCochains a t) :
    cutTranslationD S (mulCochainMonomial m p) = mulCochainMonomial m (cutTranslationD S p) := by
  funext s
  unfold cutTranslationD cochainTruncate polynomialTranslationD mulCochainMonomial
  simp only [map_sum,map_smul,sum_mul,Derivation.leibniz,smul_eq_mul,map_add,map_mul,hD,
    mul_zero,zero_add,translationTruncate_monomial, hM,ite_true,smul_mul_assoc]
  apply sum_congr rfl
  intro i _
  rw [mul_comm (monomial m 1)]

theorem mulCochainMonomial_mem_insert (G : Set (TranslationAlphabet a t →₀ ℕ))
    (m : TranslationAlphabet a t →₀ ℕ) (p : TranslationPolynomialCochains a t) :
    InTranslationIdeal (insert m G) (mulCochainMonomial m p) := by
  intro s
  apply (exponentIdeal (insert m G) : Ideal (TranslationPolynomial a t)).mul_mem_left
  apply Ideal.subset_span
  exact ⟨m,Set.mem_insert m G,rfl⟩

theorem mulCochainMonomial_weight (S : Set (TranslationAlphabet a t))
    (m : TranslationAlphabet a t →₀ ℕ) (hM : translationAllowedExponent S m)
    {p : TranslationPolynomialCochains a t} {μ ν : Fin t → ℕ}
    (hp : IsCutTranslationWeight S p v q ν) (hμ : ∀ i, ν i + translationExponentContent m i.succ = μ i) :
    IsCutTranslationWeight S (mulCochainMonomial m p) (v + m.degree) q μ := by
  refine ⟨⟨fun s hs => by rw [mulCochainMonomial,hp.1.1 s hs,zero_mul],?_⟩,?_⟩
  · intro s b hb
    obtain ⟨d,hd,rfl⟩ := support_mul_monomial_one.1 hb
    have he := hp.1.2 s d hd
    refine ⟨by rw [map_add,he.1],?_⟩
    intro i
    rw [translationExponentContent_add,add_right_comm,he.2,hμ]
  · funext s
    change translationTruncate S (p s * monomial m 1) = _
    rw [map_mul,translationTruncate_monomial,ite_eq_left hM]
    exact congrArg (· * monomial m 1) (congrFun hp.2 s)

def translationIdealProject (G : Set (TranslationAlphabet a t →₀ ℕ))
    (p : TranslationPolynomialCochains a t) : TranslationPolynomialCochains a t :=
  fun s => exponentIdealProject G (p s)

theorem sub_translationIdealProject_mem (G : Set (TranslationAlphabet a t →₀ ℕ))
    (p : TranslationPolynomialCochains a t) : InTranslationIdeal G (p - translationIdealProject G p) :=
  fun s => sub_exponentIdealProject_mem G (p s)

private theorem translationIdealProject_support (G : Set (TranslationAlphabet a t →₀ ℕ))
    (p : TranslationPolynomialCochains a t) (s : Finset (Fin t)) :
    (translationIdealProject G p s).support = (p s).support.filter (fun b => ¬∃ d ∈ G, d ≤ b) :=
  exponentIdealProject_support G (p s)

theorem translationIdealProject_weight (G : Set (TranslationAlphabet a t →₀ ℕ))
    (S : Set (TranslationAlphabet a t)) {p : TranslationPolynomialCochains a t} {μ : Fin t → ℕ}
    (hp : IsCutTranslationWeight S p v q μ) :
    IsCutTranslationWeight S (translationIdealProject G p) v q μ := by
  refine ⟨⟨fun s hs => ?_,?_⟩,?_⟩
  · change exponentIdealProject G (p s) = 0
    rw [hp.1.1 s hs,exponentIdealProject_eq_zero]
    exact Ideal.zero_mem _
  · intro s b hb
    rw [translationIdealProject_support] at hb
    exact hp.1.2 s b (mem_filter.1 hb).1
  · funext s
    change translationTruncate S (exponentIdealProject G (p s)) = _
    rw [translationTruncate_exponentIdealProject]
    exact congrArg (exponentIdealProject G) (congrFun hp.2 s)

theorem exists_divide_translationIdealProject (G : Set (TranslationAlphabet a t →₀ ℕ))
    (m : TranslationAlphabet a t →₀ ℕ) {p : TranslationPolynomialCochains a t}
    (hp : InTranslationIdeal (insert m G) p) :
    ∃ y, mulCochainMonomial m y = translationIdealProject G p := by
  have he (s : Finset (Fin t)) := exists_divide_monomial_of_support m (translationIdealProject G p s)
    (exponentIdealProject_insert_support G m (p s) (hp s))
  choose y hy using he
  exact ⟨y,funext hy⟩

end
end Foulkes.FixedScale.Parts
