import Foulkes.Parts.TranslationQuotientBasis
import Foulkes.Finite.Weights

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

noncomputable section

variable {a t : ℕ}

abbrev TranslationOuterDegree (a t v : ℕ) := {b : TranslationAlphabet a t →₀ ℕ // b.degree = v}

noncomputable instance (a t v : ℕ) : Fintype (TranslationOuterDegree a t v) :=
  (Finsupp.finite_of_degree_eq v).fintype

def translationQuotientWeight (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (v : ℕ) : MvPolynomial (Fin t) ℤ :=
  ∑ b : TranslationOuterDegree a t v,
    if translationAllowedExponent S b.val ∧ ¬∃ d ∈ G, d ≤ b.val then
      monomial (stripExponent (fun i => translationExponentContent b.val i.succ)) 1
    else 0

private theorem translationEuler_expansion (t : ℕ) :
    (∏ i : Fin t, (1 - X i : MvPolynomial (Fin t) ℤ)) =
      ∑ s : Finset (Fin t), monomial (stripExponent (fun i => if i ∈ s then 1 else 0)) ((-1 : ℤ)^s.card) := by
  simp_rw [sub_eq_add_neg]
  rw [prod_one_add]
  have he : (univ : Finset (Fin t)).powerset = univ := by ext s; simp
  rw [he]
  apply sum_congr rfl
  intro s _
  rw [prod_neg]
  have hExp : (∑ j ∈ s, Finsupp.single j (1 : ℕ)) =
      stripExponent (fun i => if i ∈ s then 1 else 0) := by
    apply Finsupp.ext
    intro i
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, stripExponent_apply]
    by_cases hi : i ∈ s
    · rw [sum_eq_single_of_mem i hi]
      · simp [hi]
      · intro j _ hj
        rw [ite_eq_right hj]
    · rw [ite_eq_right hi]
      exact sum_eq_zero (fun j hj => ite_eq_right (show j ≠ i from fun he => hi (he ▸ hj)))
  have hM : (∏ i ∈ s, (X i : MvPolynomial (Fin t) ℤ)) =
      monomial (stripExponent (fun i => if i ∈ s then 1 else 0)) 1 := by
    simp only [X, ← monomial_sum_one]
    rw [hExp]
  have hC : (C ((-1 : ℤ)^s.card) : MvPolynomial (Fin t) ℤ) = (-1)^s.card := by simp
  rw [hM, ← hC, C_mul_monomial, mul_one]

private theorem quotientCochainIndex_card_sum (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (v q : ℕ) (μ : Fin t → ℕ) :
    (Fintype.card (QuotientCochainIndex S G v q μ) : ℤ) =
      ∑ s : Finset (Fin t), ∑ b : TranslationOuterDegree a t v,
        if s.card = q ∧ translationAllowedExponent S b.val ∧
          (¬∃ d ∈ G, d ≤ b.val) ∧
          (∀ i, translationExponentContent b.val i.succ + (if i ∈ s then 1 else 0) = μ i) then 1 else 0 := by
  let D := Finset (Fin t) × TranslationOuterDegree a t v
  let p (z : D) := z.1.card = q ∧ translationAllowedExponent S z.2.val ∧
    (¬∃ d ∈ G, d ≤ z.2.val) ∧
    ∀ i, translationExponentContent z.2.val i.succ + (if i ∈ z.1 then 1 else 0) = μ i
  let e : QuotientCochainIndex S G v q μ ≃ {z : D // p z} :=
    { toFun := fun b => ⟨(b.val.labels,⟨b.val.exponent,b.val.degree_eq⟩),
        b.val.labels_card,b.val.allowed,b.property,b.val.weight_eq⟩
      invFun := fun z => ⟨⟨z.val.1,z.val.2.val,z.property.1,z.val.2.property,z.property.2.1,
        z.property.2.2.2⟩,z.property.2.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]
  change ((univ.filter p).card : ℤ) = _
  rw [card_filter, Nat.cast_sum, Fintype.sum_prod_type]
  simp [apply_ite]

/-- Reading the quotient invariants at a torus weight equals multiplication by
the translation Euler factor followed by coefficient extraction. -/
theorem cutPolynomialQuotientKernel_coeff (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (v : ℕ) (μ : Fin t → ℕ)
    (hS : IsTranslationStable S) (hG : IsTranslationIdealStable S G) (hVan : CutTranslationVanishing S v μ)
    (hIdeal : CutTranslationIdealVanishing S G v μ) :
    (Module.finrank ℂ (cutPolynomialQuotientDifferential S G v μ 0).ker : ℤ) =
      ((∏ i : Fin t, (1 - X i)) * translationQuotientWeight S G v).coeff (stripExponent μ) := by
  rw [cutPolynomialQuotientKernel_euler S G v μ hS hG hVan hIdeal,translationEuler_expansion]
  let Q (s : Finset (Fin t)) (b : TranslationOuterDegree a t v) :=
    translationAllowedExponent S b.val ∧ (¬∃ d ∈ G, d ≤ b.val) ∧
      ∀ i, translationExponentContent b.val i.succ + (if i ∈ s then 1 else 0) = μ i
  have hL : (∑ q ∈ range (t+1), (-1 : ℤ)^q * (Module.finrank ℂ (cutPolynomialQuotient S G v μ q) : ℤ)) =
      ∑ s : Finset (Fin t), ∑ b : TranslationOuterDegree a t v, if Q s b then (-1 : ℤ)^s.card else 0 := by
    simp_rw [cutPolynomialQuotient_finrank,quotientCochainIndex_card_sum,Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    have hs : s.card ∈ range (t+1) := by
      have h := card_le_univ s
      simp only [Fintype.card_fin] at h
      exact mem_range.2 (Nat.lt_succ_of_le h)
    rw [sum_eq_single_of_mem s.card hs]
    · by_cases h : Q s b <;> simp [Q] at h ⊢
    · intro q _ hq
      simp [Ne.symm hq]
  rw [hL,translationQuotientWeight,sum_mul,coeff_sum]
  apply sum_congr rfl
  intro s _
  rw [mul_sum,coeff_sum]
  apply sum_congr rfl
  intro b _
  by_cases h : translationAllowedExponent S b.val ∧ ¬∃ d ∈ G, d ≤ b.val
  · simp only [ite_eq_left h,monomial_mul_monomial,mul_one,coeff_monomial]
    have he : stripExponent (fun i => if i ∈ s then 1 else 0) +
        stripExponent (fun i => translationExponentContent b.val i.succ) = stripExponent μ ↔
        ∀ i, translationExponentContent b.val i.succ + (if i ∈ s then 1 else 0) = μ i := by
      rw [Finsupp.ext_iff]
      simp [stripExponent_apply,add_comm]
    have hq : Q s b ↔ stripExponent (fun i => if i ∈ s then 1 else 0) +
        stripExponent (fun i => translationExponentContent b.val i.succ) = stripExponent μ :=
      ⟨fun hq => he.2 hq.2.2,fun hh => ⟨h.1,h.2,he.1 hh⟩⟩
    simp only [hq]
  · have hq : ¬Q s b := fun hq => h ⟨hq.1,hq.2.1⟩
    simp only [ite_eq_right h,ite_eq_right hq,mul_zero,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]

end
end Foulkes.FixedScale.Parts
