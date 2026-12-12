import Foulkes.MarkedBinary.CoefficientGradient

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

private theorem exists_wordExponent {b q : ℕ} (d : FormIndex q) (hd : d.degree = b) :
    ∃ w : Fin b → FormLetter q, wordExponent w = d := by
  let E : Fin b ≃ Σ j : FormLetter q, Fin (d j) := Fintype.equivOfCardEq (by
    simpa [Fintype.card_sigma, Finsupp.degree_eq_sum] using hd.symm)
  refine ⟨fun i => (E i).1,?_⟩
  apply Finsupp.ext
  intro j
  change (∑ i, Finsupp.single (E i).1 1 : FormIndex q) j = d j
  rw [Finsupp.finsetSum_apply, E.sum_comp (fun x : Σ k : FormLetter q, Fin (d k) => (Finsupp.single x.1 1 : FormIndex q) j),
    Fintype.sum_sigma]
  simp [Finsupp.single_apply]

private def wordFactorExponent {b q : ℕ} (w : Fin b → FormLetter q) : FactorVariable b q →₀ ℕ :=
  ∑ i, Finsupp.single (factorOccurrence i (w i)) 1

private theorem factorOccurrence_eq_iff {b q : ℕ} (i i' : Fin b) (j j' : FormLetter q) :
    factorOccurrence i j = factorOccurrence i' j' ↔ i=i' ∧ j=j' := by
  cases j <;> cases j' <;> simp [factorOccurrence]

private theorem wordFactorExponent_at {b q : ℕ} (w : Fin b → FormLetter q) (i : Fin b) (j : FormLetter q) :
    wordFactorExponent w (factorOccurrence i j) = if w i=j then 1 else 0 := by
  rw [wordFactorExponent,Finsupp.finsetSum_apply,Finset.sum_eq_single_of_mem i (mem_univ i)]
  · simp [Finsupp.single_apply,factorOccurrence_eq_iff]
  · intro k _ hk
    simp [factorOccurrence_eq_iff,Ne.symm hk]

private theorem wordFactorExponent_injective (b q : ℕ) :
    Function.Injective (wordFactorExponent (b:=b) (q:=q)) := by
  intro w v hv
  funext i
  have h := congrArg (fun d : FactorVariable b q →₀ ℕ => d (factorOccurrence i (v i))) hv
  rw [wordFactorExponent_at,wordFactorExponent_at] at h
  by_contra hh
  simp [hh] at h

private theorem formalCoefficients_coeff_word {b q : ℕ} (d : FormIndex q) (w : Fin b → FormLetter q) :
    (formalCoefficients b q d).coeff (wordFactorExponent w) = if wordExponent w=d then 1 else 0 := by
  have hmono (v : Fin b → FormLetter q) : (∏ i, X (factorOccurrence i (v i)) : FactorPolynomial b q) =
      monomial (wordFactorExponent v) 1 := by
    rw [wordFactorExponent,monomial_sum_one]
    rfl
  rw [formalCoefficients_eq_sum, coeff_sum, Finset.sum_eq_single_of_mem w (mem_univ w)]
  · by_cases h : wordExponent w=d <;> simp [h,hmono,coeff_monomial]
  · intro v _ hv
    by_cases h : wordExponent v=d <;> simp [h,hmono,coeff_monomial,(wordFactorExponent_injective b q).ne hv]

private theorem degree_one_iff_single {σ : Type*} (d : σ →₀ ℕ) (hd : d.degree=1) :
    ∃ j, d = Finsupp.single j 1 := by
  have he : d.toMultiset.card = 1 := (Finsupp.card_toMultiset d).trans hd
  obtain ⟨j,hj⟩ := Multiset.card_eq_one.mp he
  exact ⟨j,(Finsupp.toMultiset_eq_iff.mp hj).trans (Multiset.toFinsupp_singleton j)⟩

/-- Actual split products detect every linear equation in the coefficients of
forms of their degree. -/
theorem linear_equation_zero {b q : ℕ} (F : Equation q)
    (hom : F.IsHomogeneous 1) (formDegree : ∀ d ∈ F.vars, d.degree = b)
    (split : aeval (formalCoefficients b q) F = 0) : F = 0 := by
  apply MvPolynomial.ext
  intro m
  by_contra! hn
  have hm : m ∈ F.support := mem_support_iff.mpr (by simpa using hn)
  have hdeg := hom (mem_support_iff.mp hm)
  change m.weight (fun _ => (1:ℕ)) = 1 at hdeg
  rw [← Finsupp.degree_eq_weight_one] at hdeg
  obtain ⟨d,rfl⟩ := degree_one_iff_single m hdeg
  have hd : d ∈ F.vars := support_subset_vars_of_mem_support hm (by simp)
  obtain ⟨w,hw⟩ := exists_wordExponent d (formDegree d hd)
  have hp := congrArg (fun P : FactorPolynomial b q => P.coeff (wordFactorExponent w)) split
  conv_lhs at hp => rw [← F.support_sum_monomial_coeff]
  simp only [map_sum, coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hp
  rw [Finset.sum_eq_single_of_mem (Finsupp.single d 1) hm] at hp
  · simp only [← C_mul_X_eq_monomial, map_mul, aeval_C, aeval_X] at hp
    change (C (F.coeff (Finsupp.single d 1)) * formalCoefficients b q d).coeff (wordFactorExponent w) = 0 at hp
    simp only [coeff_C_mul,formalCoefficients_coeff_word,hw,ite_true,mul_one] at hp
    exact (mem_support_iff.mp hm) hp
  · intro m hm' hne
    have hmdeg := hom (mem_support_iff.mp hm')
    change m.weight (fun _ => (1:ℕ)) = 1 at hmdeg
    rw [← Finsupp.degree_eq_weight_one] at hmdeg
    obtain ⟨e,rfl⟩ := degree_one_iff_single m hmdeg
    have he : d ≠ e := fun h => hne (by rw [h])
    simp [← C_mul_X_eq_monomial, coeff_C_mul, formalCoefficients_coeff_word, hw,he]

theorem constant_equation_zero {b q : ℕ} (F : Equation q)
    (hom : F.IsHomogeneous 0) (split : aeval (formalCoefficients b q) F = 0) : F = 0 := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hom
  rw [hom, aeval_C] at split
  change (C (F.coeff 0) : FactorPolynomial b q) = 0 at split
  have hn : F.coeff 0 = 0 := by
    have hh := congrArg (fun P : FactorPolynomial b q => P.coeff 0) split
    simpa using hh
  rw [hom,hn,map_zero]

end
end Foulkes.MarkedBinary
