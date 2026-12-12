import Foulkes.Parts.TranslationCutEuler
import Foulkes.Parts.TranslationIdealExtension

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial

noncomputable section

variable {a t : ℕ}

def cutPolynomialProjection (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (v : ℕ) (μ : Fin t → ℕ) (q : ℕ) :
    Module.End ℂ ↥(cutPolynomialCochainSpace S v μ q) where
  toFun p := ⟨translationIdealProject G p.val, translationIdealProject_weight G S p.property⟩
  map_add' p u := by
    apply Subtype.ext
    funext s
    change exponentIdealProject G (p.val s + u.val s) =
      exponentIdealProject G (p.val s) + exponentIdealProject G (u.val s)
    ext b
    by_cases h : ∃ d ∈ G, d ≤ b <;> simp [exponentIdealProject_coeff,h]
  map_smul' c p := by
    apply Subtype.ext
    funext s
    change exponentIdealProject G (c • p.val s) = c • exponentIdealProject G (p.val s)
    ext b
    by_cases h : ∃ d ∈ G, d ≤ b <;> simp [exponentIdealProject_coeff,h]

theorem translationIdealProject_project (G : Set (TranslationAlphabet a t →₀ ℕ))
    (p : TranslationPolynomialCochains a t) :
    translationIdealProject G (translationIdealProject G p) = translationIdealProject G p := by
  funext s
  ext b
  change (exponentIdealProject G (exponentIdealProject G (p s))).coeff b = _
  by_cases h : ∃ d ∈ G, d ≤ b <;> simp [exponentIdealProject_coeff,h,translationIdealProject]

theorem translationIdealProject_cutTranslationD (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (hG : IsTranslationIdealStable S G)
    (p : TranslationPolynomialCochains a t) :
    translationIdealProject G (cutTranslationD S (translationIdealProject G p)) =
      translationIdealProject G (cutTranslationD S p) := by
  have he := cutTranslationD_mem_ideal S G hG (sub_translationIdealProject_mem G p)
  rw [cutTranslationD_sub] at he
  funext s
  change exponentIdealProject G (cutTranslationD S (translationIdealProject G p) s) =
    exponentIdealProject G (cutTranslationD S p s)
  apply (sub_eq_zero.mp ?_).symm
  rw [← exponentIdealProject_sub]
  exact (exponentIdealProject_eq_zero G _).2 (he s)

abbrev cutPolynomialQuotient (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (v : ℕ) (μ : Fin t → ℕ) (q : ℕ) :=
  (cutPolynomialProjection S G v μ q).range

def cutPolynomialQuotientDifferential (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (v : ℕ) (μ : Fin t → ℕ) (q : ℕ) :
    ↥(cutPolynomialQuotient S G v μ q) →ₗ[ℂ] ↥(cutPolynomialQuotient S G v μ (q+1)) :=
  ((cutPolynomialProjection S G v μ (q+1)).rangeRestrict.comp
    (cutPolynomialDifferential S v μ q)).comp (cutPolynomialQuotient S G v μ q).subtype

theorem cutPolynomialProjection_range_iff (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (v : ℕ) (μ : Fin t → ℕ) (q : ℕ)
    (p : ↥(cutPolynomialCochainSpace S v μ q)) :
    p ∈ cutPolynomialQuotient S G v μ q ↔ translationIdealProject G p.val = p.val := by
  constructor
  · rintro ⟨u,rfl⟩
    exact translationIdealProject_project G u.val
  · intro h
    exact ⟨p,Subtype.ext h⟩

/-- The quotient complex is exact in positive degrees when the cut complex
and the monomial ideal are both acyclic there. -/
theorem cutPolynomialQuotientDifferential_exact (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (v : ℕ) (μ : Fin t → ℕ)
    (hS : IsTranslationStable S) (hG : IsTranslationIdealStable S G) (hVan : CutTranslationVanishing S v μ)
    (hIdeal : CutTranslationIdealVanishing S G v μ) (q : ℕ) :
    (cutPolynomialQuotientDifferential S G v μ q).range =
      (cutPolynomialQuotientDifferential S G v μ (q+1)).ker := by
  apply le_antisymm
  · rintro _ ⟨p,rfl⟩
    apply LinearMap.mem_ker.2
    refine Subtype.ext (Subtype.ext ?_)
    change translationIdealProject G
      (cutTranslationD S (translationIdealProject G (cutTranslationD S p.val.val))) = 0
    rw [translationIdealProject_cutTranslationD S G hG,
      cutTranslationD_squared hS p.val.property.1]
    funext s
    exact (exponentIdealProject_eq_zero G _).2 (Ideal.zero_mem _)
  · intro p hp
    have hpFix := (cutPolynomialProjection_range_iff S G v μ (q+1) p.val).1 p.property
    have hpZero : translationIdealProject G (cutTranslationD S p.val.val) = 0 :=
      congrArg (fun w : ↥(cutPolynomialQuotient S G v μ (q+1+1)) ↦ w.val.val)
        (LinearMap.mem_ker.1 hp)
    have hpClosed : InTranslationIdeal G (cutTranslationD S p.val.val) := fun s ↦
      (exponentIdealProject_eq_zero G _).1 (congrFun hpZero s)
    obtain ⟨u,hu,huClosed,huProj⟩ :=
      cutTranslationIdeal_closed_lift S G hS μ p.val.property hIdeal hpFix hpClosed
    obtain ⟨y,hy,hyD⟩ := hVan q u hu huClosed
    let z : ↥(cutPolynomialCochainSpace S v μ q) := ⟨y,hy⟩
    refine ⟨(cutPolynomialProjection S G v μ q).rangeRestrict z,Subtype.ext (Subtype.ext ?_)⟩
    change translationIdealProject G (cutTranslationD S (translationIdealProject G y)) = p.val.val
    rwa [translationIdealProject_cutTranslationD S G hG,hyD]

set_option backward.isDefEq.respectTransparency false in
theorem cutPolynomialQuotientKernel_euler (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (v : ℕ) (μ : Fin t → ℕ)
    (hS : IsTranslationStable S) (hG : IsTranslationIdealStable S G) (hVan : CutTranslationVanishing S v μ)
    (hIdeal : CutTranslationIdealVanishing S G v μ) :
    (Module.finrank ℂ (cutPolynomialQuotientDifferential S G v μ 0).ker : ℤ) =
      ∑ q ∈ range (t+1), (-1 : ℤ)^q * (Module.finrank ℂ (cutPolynomialQuotient S G v μ q) : ℤ) := by
  have hLast : cutPolynomialQuotientDifferential S G v μ t = 0 := by
    apply LinearMap.ext
    intro p
    refine Subtype.ext (Subtype.ext ?_)
    funext s
    change exponentIdealProject G (cutTranslationD S p.val.val s) = 0
    have hs : s.card ≠ t+1 := by
      have h := card_le_univ s
      rw [Fintype.card_fin] at h
      omega
    rw [(cutTranslationD_weight p.val.property.1).1.1 s hs]
    exact (exponentIdealProject_eq_zero G _).2 (Ideal.zero_mem _)
  let X (q : ℕ) := ↥(cutPolynomialQuotient S G v μ q)
  let (q : ℕ) : AddCommGroup (X q) :=
    inferInstanceAs (AddCommGroup ↥(cutPolynomialQuotient S G v μ q))
  let (q : ℕ) : Module ℂ (X q) :=
    inferInstanceAs (Module ℂ ↥(cutPolynomialQuotient S G v μ q))
  let (q : ℕ) : FiniteDimensional ℂ (X q) :=
    inferInstanceAs (FiniteDimensional ℂ ↥(cutPolynomialQuotient S G v μ q))
  let d (q : ℕ) : X q →ₗ[ℂ] X (q+1) := cutPolynomialQuotientDifferential S G v μ q
  have he (q : ℕ) : (d q).range = (d (q+1)).ker :=
    cutPolynomialQuotientDifferential_exact S G v μ hS hG hVan hIdeal q
  have hz : d t = 0 := hLast
  change (Module.finrank ℂ (d 0).ker : ℤ) =
    ∑ q ∈ range (t+1), (-1 : ℤ)^q * (Module.finrank ℂ (X q) : ℤ)
  exact (alternating_finrank_eq_ker (X := X) d he t hz).symm

end
end Foulkes.FixedScale.Parts
