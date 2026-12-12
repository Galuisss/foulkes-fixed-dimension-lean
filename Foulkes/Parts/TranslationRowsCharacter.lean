import Foulkes.Parts.TranslationRowsLift
import Foulkes.Parts.TranslationQuotientCharacter

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {v a t : ℕ}
abbrev GridWords (v a t : ℕ) := WordEuclidean (Fin v × Fin a) (t+1)

def wordClosedWeightRows (P : (Fin v → ℕ) → Prop) (μ : Fin t → ℕ) :
    Submodule ℂ (GridWords v a t) where
  carrier := {z | z ∈ wordClosedRows P ∧ ∀ i : Fin t, wordLie i.succ i.succ z = (μ i : ℂ) • z}
  zero_mem' := ⟨(wordClosedRows P).zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨hx,hD⟩ ⟨hy,hD'⟩
    exact ⟨(wordClosedRows P).add_mem hx hy,fun i ↦ by rw [map_add,hD i,hD' i,smul_add]⟩
  smul_mem' := by
    rintro c x ⟨hx,hD⟩
    exact ⟨(wordClosedRows P).smul_mem c hx,fun i ↦ by rw [map_smul,hD i,smul_comm c (μ i : ℂ)]⟩

private theorem translationCochainsCode_zeroInclude (z : GridWords v a t) (s : Finset (Fin t)) :
    translationCochainsCode (exteriorZeroInclude z) s = if s = ∅ then translationGridCode z else 0 := by
  by_cases hs : s = ∅
  · subst s
    unfold translationCochainsCode
    rw [exteriorZeroInclude_empty,ite_eq_left rfl]
  · unfold translationCochainsCode
    rw [exteriorZeroInclude_nonempty _ hs,map_zero,ite_eq_right hs]

private theorem translationIdealProject_cochainTruncate (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (p : TranslationPolynomialCochains a t) :
    translationIdealProject G (cochainTruncate S p) = cochainTruncate S (translationIdealProject G p) :=
  funext (fun s ↦ (translationTruncate_exponentIdealProject S G (p s)).symm)

private theorem translate_project_closed (P : (Fin v → ℕ) → Prop) (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (hCode : ∀ z : GridWords v a t,
      translationGridCode (wordRowsProject P z) = exponentIdealProject G (translationTruncate S (translationGridCode z)))
    (z : GridWords v a t) :
    translationIdealProject G (cutTranslationD S (translationCochainsCode (exteriorZeroInclude z))) = 0 ↔
      ∀ i : Fin t, translationGridCode (wordRowsProject P (wordLie 0 i.succ z)) = 0 := by
  change translationIdealProject G (cochainTruncate S (polynomialTranslationD _)) = 0 ↔ _
  rw [← translationCochainsCode_D]
  constructor
  · intro h i
    have he := congrFun h {i}
    change exponentIdealProject G (translationTruncate S
      (translationGridCode (wordTranslationD (exteriorZeroInclude z) {i}))) = 0 at he
    rwa [wordTranslationD_singleton,exteriorZeroInclude_empty,← hCode] at he
  · intro h
    funext s
    change exponentIdealProject G (translationTruncate S
      (translationGridCode (wordTranslationD (exteriorZeroInclude z) s))) = 0
    by_cases hs : s.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.1 hs
      rw [wordTranslationD_singleton,exteriorZeroInclude_empty,← hCode,h]
    · rw [← hCode]
      have he (i : Fin t) (hi : i ∈ s) : s.erase i ≠ ∅ := by
        intro hempty
        have hc := card_erase_of_mem hi
        rw [hempty,card_empty] at hc
        have := card_pos.2 ⟨i,hi⟩
        omega
      have hz : wordTranslationD (exteriorZeroInclude z) s = 0 := by
        simp only [wordTranslationD,translationDifferential,LinearMap.sum_apply,WithLp.ofLp_sum,
          Finset.sum_apply,Module.End.mul_apply,exteriorCreate_apply,exteriorCoeffAction_apply]
        apply sum_eq_zero
        intro i _
        by_cases hi : i ∈ s
        · rw [ite_eq_left hi,exteriorZeroInclude_nonempty z (he i hi),map_zero,smul_zero]
        · rw [ite_eq_right hi]
      rw [hz,map_zero,map_zero]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The word and polynomial models give the same translation-invariant weight space
whenever the row projection implements the monomial cut in the polynomial model. -/
theorem wordClosedWeightRows_finrank (P : (Fin v → ℕ) → Prop) (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (μ : Fin t → ℕ)
    (hSym : ∀ (d : Fin v → ℕ) (σ : Equiv.Perm (Fin v)), P (d ∘ σ) ↔ P d)
    (hCode : ∀ z : GridWords v a t, translationGridCode (wordRowsProject P z) =
      exponentIdealProject G (translationTruncate S (translationGridCode z))) :
    Module.finrank ℂ (wordClosedWeightRows (a := a) P μ) =
      Module.finrank ℂ (cutPolynomialQuotientDifferential S G v μ 0).ker := by
  let p (z : GridWords v a t) := translationCochainsCode (exteriorZeroInclude z)
  have hP {z : GridWords v a t} (hz : z ∈ wordClosedWeightRows P μ) :
      p z = translationIdealProject G (cochainTruncate S (p z)) := by
    funext s
    change p z s = exponentIdealProject G (translationTruncate S (p z s))
    rw [show p z s = _ from translationCochainsCode_zeroInclude z s]
    by_cases hs : s = ∅
    · rw [ite_eq_left hs,← hCode,hz.1.1]
    · rw [ite_eq_right hs,map_zero]
      symm
      rw [exponentIdealProject_eq_zero]
      exact Ideal.zero_mem _
  have hCut {z : GridWords v a t} (hz : z ∈ wordClosedWeightRows P μ) :
      cochainTruncate S (p z) = p z := by
    calc
      _ = cochainTruncate S (translationIdealProject G (cochainTruncate S (p z))) := congrArg _ (hP hz)
      _ = translationIdealProject G (cochainTruncate S (cochainTruncate S (p z))) :=
        (translationIdealProject_cochainTruncate S G _).symm
      _ = translationIdealProject G (cochainTruncate S (p z)) := by
        apply congrArg (translationIdealProject G)
        funext s
        exact translationTruncate_truncate S S (fun _ h => h) ((p z) s)
      _ = _ := (hP hz).symm
  have hPWeight {z : GridWords v a t} (hz : z ∈ wordClosedWeightRows P μ) :
      IsCutTranslationWeight S (p z) v 0 μ :=
    ⟨translationCochainsCode_weight μ ⟨_,exteriorZeroInclude_torus μ z hz.2 hz.1.2.1⟩,hCut hz⟩
  let F : ↥(wordClosedWeightRows (a := a) P μ) →ₗ[ℂ] (cutPolynomialQuotientDifferential S G v μ 0).ker :=
    { toFun z := ⟨⟨⟨p z.val,hPWeight z.property⟩,
        (cutPolynomialProjection_range_iff S G v μ 0 _).2 (by simpa only [hCut z.property] using (hP z.property).symm)⟩,
        LinearMap.mem_ker.2 (Subtype.ext (Subtype.ext ((translate_project_closed P S G hCode z.val).2
          (fun i ↦ by rw [z.property.1.2.2,map_zero]))))⟩
      map_add' x y := by
        refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
        funext s
        change p (x.val+y.val) s = p x.val s + p y.val s
        by_cases hs : s = ∅ <;> simp [p,translationCochainsCode_zeroInclude,hs]
      map_smul' c x := by
        refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
        funext s
        change p (c • x.val) s = c • p x.val s
        by_cases hs : s = ∅ <;> simp [p,translationCochainsCode_zeroInclude,hs] }
  have hFull {z : GridWords v a t} (hz : z ∈ wordClosedWeightRows P μ) :=
    translationWord_full_content
      (show ↥(wordTranslationTorus (gridBlockGroup v a) μ 0) from
        ⟨_,exteriorZeroInclude_torus μ z hz.2 hz.1.2.1⟩) ∅
  have hInj : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    have hx := hFull x.property
    have hy := hFull y.property
    rw [exteriorZeroInclude_empty] at hx hy
    apply translationGridCode_eq_of_weight (translationFullContent a v 0 μ ∅)
      _ _ hx hy x.property.1.2.1 y.property.1.2.1
    have he := congrArg (fun z : (cutPolynomialQuotientDifferential S G v μ 0).ker => z.val.val.val ∅) h
    simpa [F,p,translationCochainsCode_zeroInclude] using he
  have hSurj : Function.Surjective F := by
    intro Y
    let y := Y.val.val.val
    have hy := Y.val.val.property
    have hyP := (cutPolynomialProjection_range_iff S G v μ 0 Y.val.val).1 Y.val.property
    obtain ⟨Z,hZ⟩ := translationCochainsCode_mem_torus μ y hy.1
    let z := wordRowsProject P (Z.val ∅)
    have hzP : p z = y := by
      funext s
      change translationCochainsCode (exteriorZeroInclude z) s = y s
      rw [translationCochainsCode_zeroInclude]
      by_cases hs : s = ∅
      · subst s
        rw [ite_eq_left rfl]
        change translationGridCode (wordRowsProject P (Z.val ∅)) = _
        rw [hCode,show translationGridCode (Z.val ∅) = y ∅ from congrFun hZ ∅,
          show translationTruncate S (y ∅) = y ∅ from congrFun hy.2 ∅]
        exact congrFun hyP ∅
      · rw [ite_eq_right hs]
        exact (hy.1.1 s (fun h => hs (card_eq_zero.mp h))).symm
    have hzFixed (g : gridBlockGroup v a) : wordEuclideanPerm g.val z = z :=
      wordRowsProject_fixed P hSym (fun g =>
        congrArg (fun u : WordTranslationVectors (Fin v × Fin a) t => u ∅) (Z.property.2.2 g)) g
    have hzEig (i : Fin t) : wordLie i.succ i.succ z = (μ i : ℂ) • z := by
      have h := congrArg (fun u : WordTranslationVectors (Fin v × Fin a) t => u ∅) (Z.property.2.1 i)
      have h' : wordLie i.succ i.succ (Z.val ∅) = (μ i : ℂ) • (Z.val ∅) := by
        simpa only [totalTailOperator_empty,wordTailAction,PiLp.smul_apply] using h
      rw [← wordRowsProject_wordLie,h',map_smul]
    have hZero : translationIdealProject G (cutTranslationD S (p z)) = 0 := by
      rw [hzP]
      exact congrArg (fun u : ↥(cutPolynomialQuotient S G v μ 1) => u.val.val)
        (LinearMap.mem_ker.1 Y.property)
    have hzClosed (i : Fin t) : wordRowsProject P (wordLie 0 i.succ z) = 0 := by
      let Z' : ↥(wordTranslationTorus (gridBlockGroup v a) μ 0) :=
        ⟨exteriorZeroInclude z,exteriorZeroInclude_torus μ z hzEig hzFixed⟩
      let W := wordTranslationTorusMap (gridBlockGroup v a) μ 0 Z'
      have he := translationWord_full_content W {i}
      change ∀ w, wordTranslationD (exteriorZeroInclude z) {i} w ≠ 0 → _ at he
      rw [wordTranslationD_singleton,exteriorZeroInclude_empty] at he
      apply translationGridCode_eq_zero_of_weight (translationFullContent a v 1 μ {i}) _
        (wordRowsProject_weight _ he) (wordRowsProject_fixed _ hSym (fun g => by rw [← wordLie_perm,hzFixed]))
      exact (translate_project_closed P S G hCode z).1 hZero i
    refine ⟨⟨z,⟨wordRowsProject_project_of_le (fun _ h => h) _,hzFixed,hzClosed⟩,hzEig⟩,
      Subtype.ext (Subtype.ext (Subtype.ext hzP))⟩
  exact (LinearEquiv.ofBijective F ⟨hInj,hSurj⟩).finrank_eq

end
end Foulkes.FixedScale.Parts
