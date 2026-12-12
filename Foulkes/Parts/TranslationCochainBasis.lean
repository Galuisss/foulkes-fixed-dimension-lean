import Foulkes.Parts.TranslationCutEuler

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial

noncomputable section

variable {a t v q : ℕ}

structure CutCochainIndex (S : Set (TranslationAlphabet a t)) (v q : ℕ) (μ : Fin t → ℕ) where
  labels : Finset (Fin t)
  exponent : TranslationAlphabet a t →₀ ℕ
  labels_card : labels.card = q
  degree_eq : exponent.degree = v
  allowed : translationAllowedExponent S exponent
  weight_eq : ∀ i, translationExponentContent exponent i.succ + (if i ∈ labels then 1 else 0) = μ i

@[ext]
theorem CutCochainIndex.ext {S : Set (TranslationAlphabet a t)} {μ : Fin t → ℕ}
    {i j : CutCochainIndex S v q μ} (hLabels : i.labels = j.labels) (hExp : i.exponent = j.exponent) :
    i = j := by
  cases i
  cases j
  cases hLabels
  cases hExp
  rfl

instance (S : Set (TranslationAlphabet a t)) (v q : ℕ) (μ : Fin t → ℕ) :
    Fintype (CutCochainIndex S v q μ) := by
  let _ : Fintype {b : TranslationAlphabet a t →₀ ℕ // b.degree = v} :=
    (Finsupp.finite_of_degree_eq v).fintype
  let D := {b : TranslationAlphabet a t →₀ ℕ // b.degree = v}
  let f (i : CutCochainIndex S v q μ) : Finset (Fin t) × D := (i.labels,⟨i.exponent,i.degree_eq⟩)
  let _ : Finite (CutCochainIndex S v q μ) :=
    Finite.of_injective f (fun _ _ h =>
        CutCochainIndex.ext (congrArg Prod.fst h) (congrArg (fun x : Finset (Fin t) × D => x.2.val) h))
  exact Fintype.ofFinite _

private def cutCochainBasisVector (S : Set (TranslationAlphabet a t)) (μ : Fin t → ℕ)
    (i : CutCochainIndex S v q μ) : ↥(cutPolynomialCochainSpace S v μ q) := by
  let p : TranslationPolynomialCochains a t :=
    fun s => if s = i.labels then monomial i.exponent 1 else 0
  refine ⟨p,⟨⟨fun s hs => ?_,?_⟩,?_⟩⟩
  · exact ite_eq_right (show s ≠ i.labels from fun h => hs (h.symm ▸ i.labels_card))
  · intro s b hb
    by_cases hs : s = i.labels
    · subst s
      have he : b = i.exponent := by simpa [p,support_monomial] using hb
      subst b
      exact ⟨i.degree_eq,i.weight_eq⟩
    · simp [p,hs] at hb
  · funext s
    change translationTruncate S (p s) = p s
    by_cases hs : s = i.labels
    · simp [p,hs,translationTruncate_monomial,i.allowed]
    · simp [p,hs]

def cutCochainCoefficients (S : Set (TranslationAlphabet a t)) (v q : ℕ) (μ : Fin t → ℕ) :
    ↥(cutPolynomialCochainSpace S v μ q) →ₗ[ℂ] CutCochainIndex S v q μ → ℂ where
  toFun p i := (p.val i.labels).coeff i.exponent
  map_add' _ _ := rfl
  map_smul' _ _ := funext fun _ => coeff_smul _ _ _

theorem cutCochainCoefficients_injective (S : Set (TranslationAlphabet a t)) (v q : ℕ) (μ : Fin t → ℕ) :
    Function.Injective (cutCochainCoefficients S v q μ) := by
  intro p g h
  apply Subtype.ext
  funext s
  ext b
  by_cases hs : s.card = q
  · by_cases hp : b ∈ (p.val s).support
    · have hp' := p.property.1.2 s b hp
      let i : CutCochainIndex S v q μ :=
        ⟨s,b,hs,hp'.1,(translationTruncate_fixed S _).1 (congrFun p.property.2 s) b hp,hp'.2⟩
      exact congrFun h i
    · by_cases hg : b ∈ (g.val s).support
      · have hg' := g.property.1.2 s b hg
        let i : CutCochainIndex S v q μ :=
          ⟨s,b,hs,hg'.1,(translationTruncate_fixed S _).1 (congrFun g.property.2 s) b hg,hg'.2⟩
        exact congrFun h i
      · rw [notMem_support_iff.1 hp,notMem_support_iff.1 hg]
  · rw [p.property.1.1 s hs,g.property.1.1 s hs]

private theorem cutCochainBasisVector_apply (S : Set (TranslationAlphabet a t)) (v q : ℕ) (μ : Fin t → ℕ)
    (i j : CutCochainIndex S v q μ) :
    cutCochainCoefficients S v q μ (cutCochainBasisVector S μ i) j = if i = j then 1 else 0 := by
  change (if j.labels = i.labels then monomial i.exponent (1 : ℂ) else 0).coeff j.exponent = _
  by_cases h : i = j
  · subst j
    simp
  · rw [ite_eq_right h]
    by_cases hs : j.labels = i.labels
    · have hExp : i.exponent ≠ j.exponent := fun he => h (CutCochainIndex.ext hs.symm he)
      rw [ite_eq_left hs,coeff_monomial,ite_eq_right hExp]
    · simp [hs]

theorem cutCochainCoefficients_surjective (S : Set (TranslationAlphabet a t)) (v q : ℕ) (μ : Fin t → ℕ) :
    Function.Surjective (cutCochainCoefficients S v q μ) := by
  intro f
  refine ⟨∑ i : CutCochainIndex S v q μ, f i • cutCochainBasisVector S μ i,?_⟩
  funext j
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,cutCochainBasisVector_apply]
  rw [sum_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- The cut polynomial cochain dimension is the number of admissible
outer exponents and exterior labels. -/
theorem cutPolynomialCochainSpace_finrank (S : Set (TranslationAlphabet a t)) (v q : ℕ) (μ : Fin t → ℕ) :
    Module.finrank ℂ (cutPolynomialCochainSpace S v μ q) = Fintype.card (CutCochainIndex S v q μ) := by
  let e := LinearEquiv.ofBijective (cutCochainCoefficients S v q μ)
    ⟨cutCochainCoefficients_injective S v q μ,cutCochainCoefficients_surjective S v q μ⟩
  rw [e.finrank_eq,Module.finrank_fintype_fun_eq_card]

end
end Foulkes.FixedScale.Parts
