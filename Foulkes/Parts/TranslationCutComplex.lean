import Foulkes.Parts.TranslationPolynomialComplex
import Foulkes.Parts.TranslationTruncate

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial

noncomputable section

variable {a t v q : ℕ}

def cochainTruncate (S : Set (TranslationAlphabet a t)) (p : TranslationPolynomialCochains a t) :
    TranslationPolynomialCochains a t :=
  fun s => translationTruncate S (p s)

def cutTranslationD (S : Set (TranslationAlphabet a t)) (p : TranslationPolynomialCochains a t) :
    TranslationPolynomialCochains a t :=
  cochainTruncate S (polynomialTranslationD p)

def IsCutTranslationWeight (S : Set (TranslationAlphabet a t)) (p : TranslationPolynomialCochains a t)
    (v q : ℕ) (μ : Fin t → ℕ) : Prop :=
  IsTranslationWeight p v q μ ∧ cochainTruncate S p = p

def IsTranslationStable (S : Set (TranslationAlphabet a t)) : Prop :=
  ∀ i, ∀ m ∈ S, translationTruncate S (translationDerivation i (X m)) = 0

theorem cochainTruncate_zero (S : Set (TranslationAlphabet a t)) :
    cochainTruncate S 0 = 0 := by
  funext s
  exact map_zero _

theorem cutTranslationD_zero (S : Set (TranslationAlphabet a t)) :
    cutTranslationD S 0 = 0 := by
  funext s
  simp [cutTranslationD,cochainTruncate,polynomialTranslationD]

theorem isCutTranslationWeight_zero (S : Set (TranslationAlphabet a t)) (μ : Fin t → ℕ) :
    IsCutTranslationWeight S 0 v q μ :=
  ⟨⟨fun _ _ => rfl,fun _ _ h => by simp at h⟩,cochainTruncate_zero S⟩

theorem IsCutTranslationWeight.mono {S T : Set (TranslationAlphabet a t)} {p : TranslationPolynomialCochains a t}
    {μ : Fin t → ℕ} (hST : S ⊆ T) (h : IsCutTranslationWeight T p v q μ) :
    IsCutTranslationWeight S p v q μ := by
  refine ⟨h.1,?_⟩
  funext s
  apply (translationTruncate_fixed S (p s)).2
  intro b hb m hm
  exact (translationTruncate_fixed T (p s)).1 (congrFun h.2 s) b hb m (hST hm)

theorem cochainTruncate_weight (S : Set (TranslationAlphabet a t)) {p : TranslationPolynomialCochains a t}
    {μ : Fin t → ℕ} (h : IsTranslationWeight p v q μ) :
    IsCutTranslationWeight S (cochainTruncate S p) v q μ := by
  refine ⟨⟨fun s hs => by unfold cochainTruncate; rw [h.1 s hs,map_zero],?_⟩,?_⟩
  · intro s b hb
    rw [cochainTruncate,translationTruncate_support] at hb
    exact h.2 s b (mem_filter.1 hb).1
  · funext s
    exact translationTruncate_truncate S S (fun _ h => h) (p s)

theorem cutTranslationD_weight {S : Set (TranslationAlphabet a t)} {p : TranslationPolynomialCochains a t}
    {μ : Fin t → ℕ} (h : IsTranslationWeight p v q μ) :
    IsCutTranslationWeight S (cutTranslationD S p) v (q + 1) μ :=
  cochainTruncate_weight S (polynomialTranslationD_weight h)

theorem cutTranslationD_truncate {S T : Set (TranslationAlphabet a t)} (hST : S ⊆ T)
    (hT : IsTranslationStable T) (p : TranslationPolynomialCochains a t) :
    cutTranslationD T (cochainTruncate T p) = cochainTruncate T (cutTranslationD S p) := by
  funext s
  simp only [cutTranslationD,cochainTruncate,polynomialTranslationD,translationTruncate_truncate S T hST,map_sum,
    map_smul]
  apply sum_congr rfl
  intro i _
  rw [translationTruncate_derivation T i (hT i)]

theorem cutTranslationD_squared {S : Set (TranslationAlphabet a t)} (hS : IsTranslationStable S)
    {p : TranslationPolynomialCochains a t} {μ : Fin t → ℕ} (h : IsTranslationWeight p v q μ) :
    cutTranslationD S (cutTranslationD S p) = 0 := by
  have he := cutTranslationD_truncate (S := S) (T := S) (fun _ h => h) hS (polynomialTranslationD p)
  change cutTranslationD S (cochainTruncate S (polynomialTranslationD p)) = 0
  rw [he]
  funext s
  change translationTruncate S (translationTruncate S (polynomialTranslationD (polynomialTranslationD p) s)) = 0
  rw [polynomialTranslationD_squared h,Pi.zero_apply,map_zero,map_zero]

theorem cutTranslationD_sub (S : Set (TranslationAlphabet a t)) (p g : TranslationPolynomialCochains a t) :
    cutTranslationD S (p - g) = cutTranslationD S p - cutTranslationD S g := by
  funext s
  unfold cutTranslationD cochainTruncate polynomialTranslationD
  simp only [Pi.sub_apply,map_sub,smul_sub,sum_sub_distrib]

theorem cochainTruncate_sub (S : Set (TranslationAlphabet a t)) (p g : TranslationPolynomialCochains a t) :
    cochainTruncate S (p - g) = cochainTruncate S p - cochainTruncate S g := by
  funext s
  exact map_sub _ _ _

theorem IsTranslationWeight.sub {p g : TranslationPolynomialCochains a t} {μ : Fin t → ℕ}
    (hp : IsTranslationWeight p v q μ) (hg : IsTranslationWeight g v q μ) :
    IsTranslationWeight (p - g) v q μ := by
  refine ⟨fun s hs => by rw [Pi.sub_apply,hp.1 s hs,hg.1 s hs,sub_zero],?_⟩
  intro s b hb
  have he : b ∈ (p s).support ∪ (g s).support := support_sub _ _ _ hb
  exact (mem_union.1 he).elim (hp.2 s b) (hg.2 s b)

theorem IsCutTranslationWeight.sub {S : Set (TranslationAlphabet a t)} {p g : TranslationPolynomialCochains a t}
    {μ : Fin t → ℕ} (hp : IsCutTranslationWeight S p v q μ) (hg : IsCutTranslationWeight S g v q μ) :
    IsCutTranslationWeight S (p - g) v q μ :=
  ⟨hp.1.sub hg.1,by rw [cochainTruncate_sub,hp.2,hg.2]⟩

theorem cutTranslationD_add (S : Set (TranslationAlphabet a t)) (p g : TranslationPolynomialCochains a t) :
    cutTranslationD S (p + g) = cutTranslationD S p + cutTranslationD S g := by
  funext s
  unfold cutTranslationD cochainTruncate polynomialTranslationD
  simp only [Pi.add_apply,map_add,smul_add,sum_add_distrib]

theorem IsCutTranslationWeight.add {S : Set (TranslationAlphabet a t)} {p g : TranslationPolynomialCochains a t}
    {μ : Fin t → ℕ} (hp : IsCutTranslationWeight S p v q μ) (hg : IsCutTranslationWeight S g v q μ) :
    IsCutTranslationWeight S (p + g) v q μ := by
  refine ⟨⟨fun s hs => by rw [Pi.add_apply,hp.1.1 s hs,hg.1.1 s hs,add_zero],?_⟩,?_⟩
  · intro s b hb
    have he : b ∈ (p s).support ∪ (g s).support := support_add hb
    exact (mem_union.1 he).elim (hp.1.2 s b) (hg.1.2 s b)
  · funext s
    change translationTruncate S (p s + g s) = p s + g s
    rw [map_add]
    exact congrArg₂ (· + ·) (congrFun hp.2 s) (congrFun hg.2 s)

end
end Foulkes.FixedScale.Parts
