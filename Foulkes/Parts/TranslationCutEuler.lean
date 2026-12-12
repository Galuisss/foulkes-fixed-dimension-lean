import Foulkes.Parts.TranslationCutVanishing
import Foulkes.Parts.TranslationEuler

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial OAI.Problem346.FiniteCharacter OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {a t : ℕ}

private theorem IsCutTranslationWeight.smul {v q : ℕ} {μ : Fin t → ℕ}
    {S : Set (TranslationAlphabet a t)} {p : TranslationPolynomialCochains a t} (c : ℂ)
    (h : IsCutTranslationWeight S p v q μ) :
    IsCutTranslationWeight S (c • p) v q μ := by
  refine ⟨⟨fun s hs => by rw [Pi.smul_apply,h.1.1 s hs,smul_zero],?_⟩,?_⟩
  · intro s b hb
    apply h.1.2 s b
    apply mem_support_iff.2
    intro hz
    exact mem_support_iff.1 hb (by rw [Pi.smul_apply,coeff_smul,hz,smul_zero])
  · funext s
    exact (map_smul (translationTruncate S) c (p s)).trans (congrArg (c • ·) (congrFun h.2 s))

def cutPolynomialCochainSpace (S : Set (TranslationAlphabet a t)) (v : ℕ) (μ : Fin t → ℕ) (q : ℕ) :
    Submodule ℂ (TranslationPolynomialCochains a t) where
  carrier := {p | IsCutTranslationWeight S p v q μ}
  zero_mem' := isCutTranslationWeight_zero S μ
  add_mem' := fun {_ _} hp hy => hp.add hy
  smul_mem' := fun c _ hp => hp.smul c

private def cutPolynomialCochainCode (S : Set (TranslationAlphabet a t)) (v : ℕ) (μ : Fin t → ℕ) (q : ℕ) :
    ↥(wordTranslationTorus (gridBlockGroup v a) μ q) →ₗ[ℂ] ↥(cutPolynomialCochainSpace S v μ q) where
  toFun z := ⟨cochainTruncate S (translationCochainsCode z.val),
    cochainTruncate_weight S (translationCochainsCode_weight μ z)⟩
  map_add' z y := by
    apply Subtype.ext
    funext s
    change translationTruncate S (translationGridCode (z.val s + y.val s)) =
      translationTruncate S (translationGridCode (z.val s)) + translationTruncate S (translationGridCode (y.val s))
    rw [map_add,map_add]
  map_smul' c z := by
    apply Subtype.ext
    funext s
    change translationTruncate S (translationGridCode (c • z.val s)) =
      c • translationTruncate S (translationGridCode (z.val s))
    rw [map_smul,map_smul]

instance cutPolynomialCochainSpace_finite (S : Set (TranslationAlphabet a t)) (v : ℕ) (μ : Fin t → ℕ)
    (q : ℕ) : FiniteDimensional ℂ ↥(cutPolynomialCochainSpace S v μ q) := by
  apply Module.Finite.of_surjective (cutPolynomialCochainCode S v μ q)
  intro p
  obtain ⟨z,hz⟩ := translationCochainsCode_mem_torus μ p.val p.property.1
  refine ⟨z, Subtype.ext ?_⟩
  change cochainTruncate S (translationCochainsCode z.val) = p.val
  rw [hz]
  exact p.property.2

private theorem cutTranslationD_smul (S : Set (TranslationAlphabet a t)) (c : ℂ)
    (p : TranslationPolynomialCochains a t) :
    cutTranslationD S (c • p) = c • cutTranslationD S p := by
  funext s
  unfold cutTranslationD cochainTruncate polynomialTranslationD
  simp only [Pi.smul_apply,map_sum,map_smul,smul_sum]
  apply sum_congr rfl
  intro i _
  have h := LinearMap.map_smul (translationDerivation i).toLinearMap c (p (s.erase i))
  change translationDerivation i (c • p (s.erase i)) = c • translationDerivation i (p (s.erase i)) at h
  rw [h,map_smul,smul_comm (exteriorInsertionSign (s.erase i) i : ℂ) c]

def cutPolynomialDifferential (S : Set (TranslationAlphabet a t)) (v : ℕ) (μ : Fin t → ℕ) (q : ℕ) :
    ↥(cutPolynomialCochainSpace S v μ q) →ₗ[ℂ] ↥(cutPolynomialCochainSpace S v μ (q + 1)) where
  toFun p := ⟨cutTranslationD S p.val,cutTranslationD_weight p.property.1⟩
  map_add' x y := Subtype.ext (cutTranslationD_add S x.val y.val)
  map_smul' c x := Subtype.ext (cutTranslationD_smul S c x.val)

theorem cutPolynomialDifferential_exact (S : Set (TranslationAlphabet a t)) (v : ℕ) (μ : Fin t → ℕ)
    (hS : IsTranslationStable S) (hVan : CutTranslationVanishing S v μ) (q : ℕ) :
    (cutPolynomialDifferential S v μ q).range = (cutPolynomialDifferential S v μ (q + 1)).ker := by
  apply le_antisymm
  · rintro _ ⟨y,rfl⟩
    exact LinearMap.mem_ker.2 (Subtype.ext (cutTranslationD_squared hS y.property.1))
  · intro p hp
    have hClosed : cutTranslationD S p.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hp)
    obtain ⟨y,hy,he⟩ := hVan q p.val p.property hClosed
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩

/-- Positive-degree cohomology vanishing gives the alternating dimension
formula for the degree-zero kernel of the cut polynomial complex. -/
theorem cutPolynomialKernel_euler (S : Set (TranslationAlphabet a t)) (v : ℕ) (μ : Fin t → ℕ)
    (hS : IsTranslationStable S) (hVan : CutTranslationVanishing S v μ) :
    (Module.finrank ℂ (cutPolynomialDifferential S v μ 0).ker : ℤ) =
      ∑ q ∈ range (t + 1), (-1 : ℤ) ^ q * (Module.finrank ℂ (cutPolynomialCochainSpace S v μ q) : ℤ) := by
  have hLast : cutPolynomialDifferential S v μ t = 0 := by
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    funext s
    have hs : s.card ≠ t + 1 := by
      have h := card_le_univ s
      rw [Fintype.card_fin] at h
      omega
    exact (cutTranslationD_weight p.property.1).1.1 s hs
  exact (alternating_finrank_eq_ker (cutPolynomialDifferential S v μ)
    (cutPolynomialDifferential_exact S v μ hS hVan) t hLast).symm

end
end Foulkes.FixedScale.Parts
