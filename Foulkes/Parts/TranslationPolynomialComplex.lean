import Foulkes.Parts.TranslationPolynomialSector
import Foulkes.Parts.WordTranslationTorus

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {v a t q : ℕ}

abbrev TranslationPolynomialCochains (a t : ℕ) := Finset (Fin t) → TranslationPolynomial a t

/-- Degree and content conditions for a polynomial translation cochain. -/
def IsTranslationWeight (p : TranslationPolynomialCochains a t) (v q : ℕ) (μ : Fin t → ℕ) : Prop :=
  (∀ s, s.card ≠ q → p s = 0) ∧
  ∀ s b, b ∈ (p s).support →
    b.degree = v ∧ ∀ i, translationExponentContent b i.succ + (if i ∈ s then 1 else 0) = μ i

def polynomialTranslationD (p : TranslationPolynomialCochains a t) : TranslationPolynomialCochains a t :=
  fun s => ∑ i ∈ s, (exteriorInsertionSign (s.erase i) i : ℂ) • translationDerivation i (p (s.erase i))

def translationCochainsCode (z : WordTranslationVectors (Fin v × Fin a) t) :
    TranslationPolynomialCochains a t :=
  fun s => translationGridCode (z s)

theorem translationCochainsCode_D (z : WordTranslationVectors (Fin v × Fin a) t) :
    translationCochainsCode (wordTranslationD z) = polynomialTranslationD (translationCochainsCode z) := by
  funext s
  unfold translationCochainsCode polynomialTranslationD
  simp only [wordTranslationD,translationDifferential,LinearMap.sum_apply,Module.End.mul_apply,
    WithLp.ofLp_sum,Finset.sum_apply,map_sum,exteriorCreate_apply]
  let F (i : Fin t) := (exteriorInsertionSign (s.erase i) i : ℂ) •
    translationDerivation i (translationGridCode (z (s.erase i)))
  change _ = ∑ i ∈ s, F i
  have he : (∑ i ∈ s, F i) = ∑ i, if i ∈ s then F i else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [he]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi,ite_eq_left hi,map_smul,exteriorCoeffAction_apply,wordTranslationRaise,
      translationGridCode_wordLie]
  · rw [ite_eq_right hi,ite_eq_right hi,map_zero]

private theorem translationGridCode_support (z : WordEuclidean (Fin v × Fin a) (t + 1))
    (b : TranslationAlphabet a t →₀ ℕ) (hb : b ∈ (translationGridCode z).support) :
    ∃ w : TranslationGridWord v a t, translationGridExponent w = b ∧ z w ≠ 0 := by
  by_contra! h
  apply mem_support_iff.1 hb
  rw [translationGridCode_apply,coeff_sum]
  apply sum_eq_zero
  intro w _
  rw [coeff_smul,translationGridMonomial_eq,coeff_monomial]
  by_cases hw : translationGridExponent w = b
  · rw [h w hw,zero_smul]
  · rw [ite_eq_right hw,smul_zero]

theorem translationCochainsCode_weight (μ : Fin t → ℕ)
    (z : ↥(wordTranslationTorus (gridBlockGroup v a) μ q)) :
    IsTranslationWeight (translationCochainsCode z.val) v q μ := by
  refine ⟨fun s hs => by unfold translationCochainsCode; rw [z.property.1 s hs,map_zero],?_⟩
  intro s b hb
  obtain ⟨w,rfl,hw⟩ := translationGridCode_support (z.val s) b hb
  refine ⟨translationGridExponent_degree w,?_⟩
  intro i
  rw [translationGridExponent_content]
  exact wordTranslation_tail_content_of_diag z.property.2.1 s w hw i

def translationFullContent (a v q : ℕ) (μ : Fin t → ℕ) (s : Finset (Fin t)) : Fin (t + 1) → ℕ :=
  Fin.cons (v * a + q - ∑ i, μ i) (fun i => μ i - if i ∈ s then 1 else 0)

theorem translationWord_full_content {μ : Fin t → ℕ}
    (z : ↥(wordTranslationTorus (gridBlockGroup v a) μ q)) (s : Finset (Fin t))
    (w : TranslationGridWord v a t) (hw : z.val s w ≠ 0) :
    colouringContent w = translationFullContent a v q μ s := by
  funext i
  cases i using Fin.cases with
  | zero =>
    have he := wordTranslation_head_content_of_diag z.property.1 z.property.2.1 s w hw
    simpa [translationFullContent,Fintype.card_prod] using he
  | succ i =>
    have he := wordTranslation_tail_content_of_diag z.property.2.1 s w hw i
    rw [translationFullContent,Fin.cons_succ,← he,Nat.add_sub_cancel]

private theorem translationExponent_full_content {μ : Fin t → ℕ}
    {p : TranslationPolynomialCochains a t} (hp : IsTranslationWeight p v q μ)
    (s : Finset (Fin t)) (b : TranslationAlphabet a t →₀ ℕ) (hb : b ∈ (p s).support) :
    translationExponentContent b = translationFullContent a v q μ s := by
  have hs : s.card = q := by
    by_contra h
    rw [hp.1 s h, support_zero] at hb
    exact notMem_empty _ hb
  have hb' := hp.2 s b hb
  have hSum := sum_congr rfl (fun i (_ : i ∈ (univ : Finset (Fin t))) => hb'.2 i)
  rw [sum_add_distrib] at hSum
  have hCard : (∑ i : Fin t, if i ∈ s then (1 : ℕ) else 0) = q := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const]
    simpa using hs
  rw [hCard] at hSum
  obtain ⟨w,hw⟩ := translationGridExponent_exists_word b hb'.1
  have ht : ∑ i, translationExponentContent b i = v * a := by
    rw [← hw,translationGridExponent_content,colouringContent_total,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_fin]
  rw [Fin.sum_univ_succ] at ht
  funext i
  cases i using Fin.cases with
  | zero =>
    change translationExponentContent b 0 = v * a + q - ∑ j, μ j
    have he : translationExponentContent b 0 + ∑ j, μ j = v * a + q := by
      rw [← hSum,← add_assoc,ht]
    exact Nat.eq_sub_of_add_eq he
  | succ i => rw [translationFullContent,Fin.cons_succ,← hb'.2 i,Nat.add_sub_cancel]

theorem translationCochainsCode_mem_torus (μ : Fin t → ℕ) (p : TranslationPolynomialCochains a t)
    (hp : IsTranslationWeight p v q μ) :
    ∃ z : ↥(wordTranslationTorus (gridBlockGroup v a) μ q), translationCochainsCode z.val = p := by
  have hf (s : Finset (Fin t)) :
      ∃ z : WordEuclidean (Fin v × Fin a) (t + 1),
        translationGridCode z = p s ∧ (p s = 0 → z = 0) ∧
        (∀ g : gridBlockGroup v a, wordEuclideanPerm g.val z = z) ∧
        ∀ w, z w ≠ 0 → ∀ i, colouringContent w i.succ + (if i ∈ s then 1 else 0) = μ i := by
    by_cases hs : p s = 0
    · exact ⟨0,by rw [map_zero,hs],fun _ => rfl,fun _ => map_zero _,fun _ h => (h rfl).elim⟩
    · have hm (b : TranslationAlphabet a t →₀ ℕ) (hb : b ∈ (p s).support) :
          b.degree = v ∧ translationExponentContent b = translationFullContent a v q μ s :=
        ⟨(hp.2 s b hb).1,translationExponent_full_content hp s b hb⟩
      obtain ⟨z,hz,hg,hW⟩ := translationGridCode_preimage (p s) _ hm
      refine ⟨z,hz,fun he => (hs he).elim,hg,?_⟩
      intro w hw i
      obtain ⟨b,hb⟩ := Finset.nonempty_iff_ne_empty.2 (fun h => hs (support_eq_empty.1 h))
      have hE := (hW w hw).trans (hm b hb).2.symm
      rw [hE]
      exact (hp.2 s b hb).2 i
  choose z hz h0 hf hw using hf
  let Z : WordTranslationVectors (Fin v × Fin a) t := WithLp.toLp 2 z
  have hZ : Z ∈ wordTranslationTorus (gridBlockGroup v a) μ q := by
    refine ⟨fun s hs => h0 s (hp.1 s hs),?_,?_⟩
    · intro i
      apply PiLp.ext
      intro s
      apply PiLp.ext
      intro w
      simp only [totalTailOperator, LinearMap.add_apply, Module.End.mul_apply, PiLp.add_apply,
        exteriorCoeffAction_apply, exteriorCreate_contract_diag_apply, wordTailAction, wordLie_diagonal_apply,
        PiLp.smul_apply,smul_eq_mul]
      change (colouringContent w i.succ : ℂ) * z s w + (if i ∈ s then Z s else 0) w = (μ i : ℂ) * z s w
      by_cases hzw : z s w = 0
      · rw [hzw,mul_zero,mul_zero,zero_add]
        split_ifs
        · exact hzw
        · rfl
      · have he := hw s w hzw i
        by_cases hi : i ∈ s
        · rw [ite_eq_left hi] at he ⊢
          change (colouringContent w i.succ : ℂ) * z s w + z s w = (μ i : ℂ) * z s w
          have hsc : (colouringContent w i.succ : ℂ) + 1 = μ i := by exact_mod_cast he
          calc
            _ = ((colouringContent w i.succ : ℂ) + 1) * z s w := by rw [add_mul,one_mul]
            _ = _ := by rw [hsc]
        · rw [ite_eq_right hi,Nat.add_zero] at he
          simp only [hi,ite_false,PiLp.zero_apply,add_zero]
          rw [he]
    · intro g
      apply PiLp.ext
      intro s
      exact hf s g
  exact ⟨⟨Z,hZ⟩,funext hz⟩

private theorem translationCochainsCode_zero (μ : Fin t → ℕ)
    (z : ↥(wordTranslationTorus (gridBlockGroup v a) μ q)) (h : translationCochainsCode z.val = 0) :
    z = 0 := by
  apply Subtype.ext
  apply PiLp.ext
  intro s
  apply translationGridCode_eq_zero_of_weight (translationFullContent a v q μ s)
  · exact translationWord_full_content z s
  · intro g
    exact congrArg (fun y : WordTranslationVectors (Fin v × Fin a) t => y s) (z.property.2.2 g)
  · exact congrFun h s

theorem polynomialTranslationD_weight {p : TranslationPolynomialCochains a t} {μ : Fin t → ℕ}
    (h : IsTranslationWeight p v q μ) : IsTranslationWeight (polynomialTranslationD p) v (q + 1) μ := by
  obtain ⟨z,rfl⟩ := translationCochainsCode_mem_torus μ p h
  rw [← translationCochainsCode_D]
  exact translationCochainsCode_weight μ ⟨wordTranslationD z.val,wordTranslationD_mem_torus z.property⟩

theorem polynomialTranslationD_squared {p : TranslationPolynomialCochains a t} {μ : Fin t → ℕ}
    (h : IsTranslationWeight p v q μ) : polynomialTranslationD (polynomialTranslationD p) = 0 := by
  obtain ⟨z,rfl⟩ := translationCochainsCode_mem_torus μ p h
  rw [← translationCochainsCode_D, ← translationCochainsCode_D]
  have hz : wordTranslationD (wordTranslationD z.val) = 0 :=
    congrArg (fun L : Module.End ℂ (WordTranslationVectors (Fin v × Fin a) t) => L z.val) wordTranslationD_sq_zero
  rw [hz]
  funext s
  exact map_zero translationGridCode

set_option maxHeartbeats 800000 in
/-- The full homogeneous polynomial algebra has vanishing positive-degree
translation cohomology in the uniform twice-tail range. -/
theorem polynomialTranslation_vanishing (p : TranslationPolynomialCochains a t) (μ : Fin t → ℕ)
    (hv : IsTranslationWeight p v (q + 1) μ) (hRoom : 2 * (∑ i, μ i) ≤ v * a)
    (hClosed : polynomialTranslationD p = 0) :
    ∃ y, IsTranslationWeight y v q μ ∧ polynomialTranslationD y = p := by
  obtain ⟨z,hz⟩ := translationCochainsCode_mem_torus μ p hv
  let D := wordTranslationTorusMap (gridBlockGroup v a) μ (q + 1)
  have hc' : translationCochainsCode (wordTranslationD z.val) = 0 :=
    (translationCochainsCode_D z.val).trans ((congrArg polynomialTranslationD hz).trans hClosed)
  have hc : D z = 0 := translationCochainsCode_zero μ (D z) hc'
  have hSlots : 2 * (∑ i, μ i) ≤ Fintype.card (Fin v × Fin a) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using hRoom
  have hExact := wordTranslation_torus_exact (gridBlockGroup v a) μ q hSlots
  have hRange : z ∈ (wordTranslationTorusMap (gridBlockGroup v a) μ q).range := by
    rw [hExact]
    exact hc
  obtain ⟨y,hy⟩ := hRange
  refine ⟨translationCochainsCode y.val,translationCochainsCode_weight μ y,?_⟩
  have hY : wordTranslationD y.val = z.val := congrArg Subtype.val hy
  exact (translationCochainsCode_D y.val).symm.trans ((congrArg translationCochainsCode hY).trans hz)

end
end Foulkes.FixedScale.Parts
