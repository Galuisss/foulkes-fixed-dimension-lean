import Foulkes.Parts.TranslationVanishing
import Foulkes.Parts.WordTranslationSpaces

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical InnerProductSpace
open Finset OAI.Problem346.FiniteCharacter

noncomputable section

variable {I : Type} [Fintype I] {t q : ℕ}

private def slotTranslationRaise (p : I) (i : Fin t) : Module.End ℂ (WordEuclidean I (t + 1)) :=
  wordLieSlot p 0 i.succ

private def slotTranslationLower (p : I) (i : Fin t) : Module.End ℂ (WordEuclidean I (t + 1)) :=
  wordLieSlot p i.succ 0

private def slotTailAction (p : I) (i j : Fin t) : Module.End ℂ (WordEuclidean I (t + 1)) :=
  wordLieSlot p i.succ j.succ

private def slotHeadAction (p : I) : Module.End ℂ (WordEuclidean I (t + 1)) :=
  wordLieSlot p 0 0

private theorem slot_differential_codifferential (p : I) :
    translationDifferential (slotTranslationRaise p) * translationCodifferential (slotTranslationLower p) =
      ∑ i, exteriorCreate i * exteriorContract i * exteriorCoeffAction (slotHeadAction (t := t) p) := by
  let R := slotTranslationRaise (t := t) p
  let L := slotTranslationLower (t := t) p
  have hSum (F G : Fin t → Module.End ℂ (WordTranslationVectors I t)) :
      (∑ i, F i) * (∑ j, G j) = ∑ i, ∑ j, F i * G j := by
    rw [sum_mul]
    simp only [mul_sum]
  have hSlot (i j : Fin t) :
      (exteriorCreate i * exteriorCoeffAction (R i)) * (exteriorContract j * exteriorCoeffAction (L j)) =
        if i = j then exteriorCreate i * exteriorContract j * exteriorCoeffAction (slotHeadAction p) else 0 := by
    have hc : Commute (exteriorCoeffAction (R i)) (exteriorContract j) := LinearMap.ext (fun z =>
      (exteriorContract_coeff_commute j (R i) z).symm)
    have hm : R i * L j = if i = j then slotHeadAction p else 0 := by
      change wordLieSlot p 0 i.succ * wordLieSlot p j.succ 0 = _
      rw [wordLieSlot_mul_same]
      simp [slotHeadAction,Fin.succ_inj]
    calc
      _ = (exteriorCreate i * exteriorContract j) * exteriorCoeffAction (R i * L j) := by
        calc
          _ = exteriorCreate i * ((exteriorCoeffAction (R i) * exteriorContract j) * exteriorCoeffAction (L j)) := by
            simp only [mul_assoc]
          _ = _ := by rw [hc.eq]; rfl
      _ = _ := by
        rw [hm]
        by_cases h : i = j
        · simp only [h,ite_true]
        · simp [h,show exteriorCoeffAction (t := t) (0 : Module.End ℂ
            (WordEuclidean I (t + 1))) = 0 from rfl]
  change (∑ i, exteriorCreate i * exteriorCoeffAction (R i)) *
    (∑ j, exteriorContract j * exteriorCoeffAction (L j)) = _
  rw [hSum]
  simp only [hSlot, sum_ite_eq, mem_univ, ite_true]

private theorem slot_coupling_eq (p : I) :
    (∑ i, ∑ j, exteriorCreate i * exteriorContract j * exteriorCoeffAction (slotTailAction (t := t) p j i)) =
      (∑ i, exteriorCoeffAction (t := t) (slotTailAction p i i)) -
        translationCodifferential (slotTranslationLower p) * translationDifferential (slotTranslationRaise p) := by
  let R := slotTranslationRaise (t := t) p
  let L := slotTranslationLower (t := t) p
  let H := slotHeadAction (t := t) p
  let E := slotTailAction (t := t) p
  have hLie (i j : Fin t) : R i * L j - L j * R i = (if i = j then H else 0) - E j i := by
    change wordLieSlot p 0 i.succ * wordLieSlot p j.succ 0 -
      wordLieSlot p j.succ 0 * wordLieSlot p 0 i.succ = _
    rw [wordLieSlot_mul_same,wordLieSlot_mul_same]
    simp [H,E,slotHeadAction,slotTailAction,Fin.succ_inj]
  have hLR (i : Fin t) : L i * R i = E i i := by
    change wordLieSlot p i.succ 0 * wordLieSlot p 0 i.succ = wordLieSlot p i.succ i.succ
    rw [wordLieSlot_mul_same, ite_eq_left rfl]
  have hl := translation_laplacian_eq R L H E hLie
  rw [slot_differential_codifferential p] at hl
  simp only [hLR] at hl
  change (∑ i, ∑ j, exteriorCreate i * exteriorContract j * exteriorCoeffAction (E j i)) =
    (∑ i, exteriorCoeffAction (E i i)) - translationCodifferential L * translationDifferential R
  rw [add_sub_right_comm] at hl
  rw [add_right_cancel hl, sub_sub_cancel]

private theorem exteriorCoeffAction_sum {J : Type*} (s : Finset J)
    (F : J → Module.End ℂ (WordEuclidean I (t + 1))) :
    exteriorCoeffAction (t := t) (∑ j ∈ s, F j) = ∑ j ∈ s, exteriorCoeffAction (F j) := by
  apply LinearMap.ext
  intro z
  apply PiLp.ext
  intro u
  simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, exteriorCoeffAction_apply]

private theorem word_coupling_eq :
    (∑ i, ∑ j, exteriorCreate i * exteriorContract j * exteriorCoeffAction (wordTailAction (I := I) j i)) =
      (∑ i, exteriorCoeffAction (t := t) (wordTailAction i i)) -
        ∑ p : I, translationCodifferential (slotTranslationLower p) * translationDifferential (slotTranslationRaise p) := by
  have he (i j : Fin t) : wordTailAction (I := I) i j = ∑ p : I, slotTailAction p i j := rfl
  have h₁ :
      (∑ i : Fin t, ∑ j : Fin t,
        exteriorCreate i * exteriorContract j * exteriorCoeffAction (wordTailAction (I := I) j i)) =
        ∑ p : I, ∑ i : Fin t, ∑ j : Fin t,
          exteriorCreate i * exteriorContract j * exteriorCoeffAction (slotTailAction p j i) := by
    simp only [he, exteriorCoeffAction_sum, mul_sum]
    calc
      _ = ∑ i : Fin t, ∑ p : I, ∑ j : Fin t,
          exteriorCreate i * exteriorContract j * exteriorCoeffAction (slotTailAction p j i) :=
        sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  rw [h₁]
  simp only [slot_coupling_eq, sum_sub_distrib]
  congr 1
  simp only [he, exteriorCoeffAction_sum]
  exact sum_comm

private theorem translation_gram_re_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (D : Module.End ℂ V) (z : V) : 0 ≤ (⟪(D.adjoint * D) z,z⟫_ℂ).re := by
  rw [Module.End.mul_apply, LinearMap.adjoint_inner_left, re_inner_self]
  exact sq_nonneg _

/-- Translation harmonic vectors of fixed total tail content vanish under the
uniform bound that twice the tail content fits in the available slots. -/
theorem wordTranslation_torus_harmonic_eq_zero (z : WordTranslationVectors I t) (hq : 0 < q)
    (hGrade : ∀ s : Finset (Fin t), s.card ≠ q → z s = 0) (head tail : ℕ) (hGap : tail < head)
    (hWeight : ∀ s w, z s w ≠ 0 → colouringContent w 0 = head ∧
      ∑ i : Fin t, colouringContent w i.succ = tail)
    (hClosed : wordTranslationD z = 0) (hCoclosed : wordTranslationDAdj z = 0) :
    z = 0 := by
  let H : Module.End ℂ (WordEuclidean I (t + 1)) := wordLie 0 0
  have hHead (s : Finset (Fin t)) : H (z s) = ((head : ℝ) : ℂ) • z s := by
    apply PiLp.ext
    intro w
    change wordLie 0 0 (z s) w = (head : ℂ) * z s w
    rw [wordLie_diagonal_apply]
    by_cases hw : z s w = 0
    · rw [hw,mul_zero,mul_zero]
    · rw [(hWeight s w hw).1]
  have hTail : ((∑ i : Fin t, exteriorCoeffAction (wordTailAction (I := I) i i)) :
      Module.End ℂ (WordTranslationVectors I t)) z = ((tail : ℝ) : ℂ) • z := by
    apply PiLp.ext
    intro s
    apply PiLp.ext
    intro w
    simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, exteriorCoeffAction_apply,
      wordTailAction, wordLie_diagonal_apply, PiLp.smul_apply, smul_eq_mul, ← sum_mul]
    by_cases hw : z s w = 0
    · rw [hw,mul_zero,mul_zero]
    · norm_cast
      rw [(hWeight s w hw).2]
  have hLie (i j : Fin t) : wordTranslationRaise (I := I) i * wordTranslationLower j -
      wordTranslationLower j * wordTranslationRaise i = (if i = j then H else 0) - wordTailAction j i := by
    unfold wordTranslationRaise wordTranslationLower wordTailAction
    rw [wordLie_commutator]
    simp [H,Fin.succ_inj]
  have hl := translation_laplacian_eq wordTranslationRaise wordTranslationLower H wordTailAction hLie
  rw [word_coupling_eq] at hl
  have h := congrArg (fun D : Module.End ℂ (WordTranslationVectors I t) => (⟪D z,z⟫_ℂ).re) hl
  change translationDifferential wordTranslationRaise z = 0 at hClosed
  change translationCodifferential wordTranslationLower z = 0 at hCoclosed
  simp only [LinearMap.add_apply, Module.End.mul_apply, hClosed,hCoclosed, map_zero,add_zero, LinearMap.sub_apply,
    inner_zero_left, Complex.zero_re, inner_sub_left, inner_add_left, Complex.sub_re, Complex.add_re] at h
  rw [exterior_head_apply H z head hHead hGrade,hTail,re_inner_real_smul,re_inner_real_smul,
    re_inner_self] at h
  have hp : 0 ≤ (⟪((∑ i : Fin t, exteriorCoeffAction (wordTranslationLower (I := I) i * wordTranslationRaise i)) :
      Module.End ℂ (WordTranslationVectors I t)) z,z⟫_ℂ).re := by
    simp only [LinearMap.sum_apply,sum_inner,re_sum]
    apply sum_nonneg
    intro i _
    rw [PiLp.inner_apply,re_sum]
    apply sum_nonneg
    intro s _
    rw [exteriorCoeffAction_apply, Module.End.mul_apply,wordTranslationLower,wordTranslationRaise, ← wordLie_adjoint 0 i.succ,
      LinearMap.adjoint_inner_left,re_inner_self]
    exact sq_nonneg _
  have hg : 0 ≤ (⟪((∑ p : I, translationCodifferential (slotTranslationLower p) *
      translationDifferential (slotTranslationRaise p)) : Module.End ℂ (WordTranslationVectors I t)) z,z⟫_ℂ).re := by
    simp only [LinearMap.sum_apply,sum_inner,re_sum]
    apply sum_nonneg
    intro p _
    rw [← translationDifferential_adjoint (slotTranslationRaise p) (slotTranslationLower p)
      (fun _ => wordLieSlot_adjoint _ _ _)]
    exact translation_gram_re_nonneg _ _
  by_contra hz
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.succ_le_iff.2 hq)
  have h2 : (tail : ℝ) < head := by exact_mod_cast hGap
  have h3 : (tail : ℝ) < (q : ℝ) * head := h2.trans_le (le_mul_of_one_le_left (by positivity) h1)
  have h4 := mul_pos (sub_pos.2 h3) (sq_pos_of_pos (norm_pos_iff.2 hz))
  nlinarith only [h,hp,hg,h4]

end
end Foulkes.FixedScale.Parts
