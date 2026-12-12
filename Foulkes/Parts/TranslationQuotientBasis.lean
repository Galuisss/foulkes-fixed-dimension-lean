import Foulkes.Parts.TranslationCochainBasis
import Foulkes.Parts.TranslationQuotientEuler

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial

noncomputable section

variable {a t : ℕ}

abbrev QuotientCochainIndex (S : Set (TranslationAlphabet a t)) (G : Set (TranslationAlphabet a t →₀ ℕ))
    (v q : ℕ) (μ : Fin t → ℕ) :=
  {i : CutCochainIndex S v q μ // ¬∃ d ∈ G, d ≤ i.exponent}

private def quotientCochainCoefficients (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (v q : ℕ) (μ : Fin t → ℕ) :
    ↥(cutPolynomialQuotient S G v μ q) →ₗ[ℂ] QuotientCochainIndex S G v q μ → ℂ where
  toFun p i := cutCochainCoefficients S v q μ p.val i.val
  map_add' p u := funext fun i ↦ congrFun (map_add (cutCochainCoefficients S v q μ) p.val u.val) i.val
  map_smul' c p := funext fun i ↦ congrFun (map_smul (cutCochainCoefficients S v q μ) c p.val) i.val

theorem cutPolynomialQuotient_finrank (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (v q : ℕ) (μ : Fin t → ℕ) :
    Module.finrank ℂ (cutPolynomialQuotient S G v μ q) =
      Fintype.card (QuotientCochainIndex S G v q μ) := by
  let f := quotientCochainCoefficients S G v q μ
  have hProj (p : ↥(cutPolynomialCochainSpace S v μ q)) (i : CutCochainIndex S v q μ) :
      cutCochainCoefficients S v q μ (cutPolynomialProjection S G v μ q p) i =
        if ∃ d ∈ G, d ≤ i.exponent then 0 else cutCochainCoefficients S v q μ p i := by
    exact exponentIdealProject_coeff G (p.val i.labels) i.exponent
  have hzero (p : ↥(cutPolynomialQuotient S G v μ q)) (i : CutCochainIndex S v q μ)
      (hi : ∃ d ∈ G, d ≤ i.exponent) : cutCochainCoefficients S v q μ p.val i = 0 := by
    have hp : cutPolynomialProjection S G v μ q p.val = p.val :=
      Subtype.ext ((cutPolynomialProjection_range_iff S G v μ q p.val).1 p.property)
    rw [← hp, hProj, ite_eq_left hi]
  have hInj : Function.Injective f := by
    intro p u h
    apply Subtype.ext
    apply cutCochainCoefficients_injective
    funext i
    by_cases hi : ∃ d ∈ G, d ≤ i.exponent
    · rw [hzero p i hi,hzero u i hi]
    · exact congrFun h ⟨i,hi⟩
  have hSurj : Function.Surjective f := by
    intro F
    let W (i : CutCochainIndex S v q μ) : ℂ := if hi : ∃ d ∈ G, d ≤ i.exponent then 0 else F ⟨i,hi⟩
    obtain ⟨p,hp⟩ := cutCochainCoefficients_surjective S v q μ W
    refine ⟨(cutPolynomialProjection S G v μ q).rangeRestrict p,?_⟩
    funext i
    change cutCochainCoefficients S v q μ (cutPolynomialProjection S G v μ q p) i.val = F i
    rw [hProj,ite_eq_right i.property,hp]
    exact dite_eq_right i.property
  rw [(LinearEquiv.ofBijective f ⟨hInj,hSurj⟩).finrank_eq,Module.finrank_fintype_fun_eq_card]

end
end Foulkes.FixedScale.Parts
