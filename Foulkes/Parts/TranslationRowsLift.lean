import Foulkes.Parts.TranslationRowsMask
import Foulkes.Parts.WordTranslationZero

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {v a t : ℕ}

theorem wordRowsProject_weight (P : (Fin v → ℕ) → Prop)
    {z : WordEuclidean (Fin v × Fin a) (t + 1)} {l : Fin (t + 1) → ℕ}
    (h : ∀ w, z w ≠ 0 → colouringContent w = l) :
    ∀ w, wordRowsProject P z w ≠ 0 → colouringContent w = l := by
  intro w hw
  apply h w
  intro he
  exact hw (by simp [wordRowsProject_apply,he])

theorem wordRowsProject_fixed (P : (Fin v → ℕ) → Prop)
    (hSym : ∀ (n : Fin v → ℕ) (σ : Equiv.Perm (Fin v)), P (n ∘ σ) ↔ P n)
    {z : WordEuclidean (Fin v × Fin a) (t + 1)}
    (hz : ∀ g : gridBlockGroup v a, wordEuclideanPerm g.val z = z) :
    ∀ g : gridBlockGroup v a, wordEuclideanPerm g.val (wordRowsProject P z) = wordRowsProject P z := by
  intro g
  rw [← wordRowsProject_perm P hSym g,hz]

private theorem nonemptyRows_fixed_of_quotientRows_fixed (k : ℕ)
    (z : WordEuclidean (Fin v × Fin a) (t + 1)) (hz : wordRowsProject (quotientRows k) z = z) :
    wordRowsProject nonemptyRows z = z := by
  rw [← hz]
  apply PiLp.ext
  intro w
  simp only [wordRowsProject_apply]
  by_cases h : quotientRows k (wordTailRowDegree w)
  · rw [ite_eq_left h,ite_eq_left h.1]
  · rw [ite_eq_right h]
    simp

theorem exteriorZeroInclude_torus (μ : Fin t → ℕ)
    (z : WordEuclidean (Fin v × Fin a) (t + 1))
    (hW : ∀ i : Fin t, wordLie i.succ i.succ z = (μ i : ℂ) • z)
    (hf : ∀ g : gridBlockGroup v a, wordEuclideanPerm g.val z = z) :
    exteriorZeroInclude z ∈ wordTranslationTorus (gridBlockGroup v a) μ 0 := by
  refine ⟨fun s h => exteriorZeroInclude_nonempty z (fun hs => h (hs ▸ card_empty)),?_,?_⟩
  · intro i
    rw [totalTailOperator_zeroInclude]
    change exteriorZeroInclude (wordLie i.succ i.succ z) = _
    rw [hW i,exteriorZeroInclude_smul]
  · intro g
    rw [exteriorCoeffAction_zeroInclude,hf g]

private theorem quotientRows_polynomial_closed (ha : 0 < a) (k : ℕ) (μ : Fin t → ℕ)
    (z : WordEuclidean (Fin v × Fin a) (t + 1)) (hz : z ∈ wordClosedRows (quotientRows k))
    (hW : WordTailHighest μ z) :
    let p := translationCochainsCode (exteriorZeroInclude z)
    IsCutTranslationWeight {translationHeadLetter a t} p v 0 μ ∧
      translationIdealProject (singletonPowerGenerators ha k) p = p ∧
      InTranslationIdeal (singletonPowerGenerators ha k) (cutTranslationD {translationHeadLetter a t} p) := by
  let Z := exteriorZeroInclude z
  let p := translationCochainsCode Z
  have hZ : Z ∈ wordTranslationTorus (gridBlockGroup v a) μ 0 := exteriorZeroInclude_torus μ z hW.1 hz.2.1
  have hQ (s : Finset (Fin t)) : wordRowsProject (quotientRows k) (Z s) = Z s := by
    by_cases hs : s = ∅
    · subst s
      rw [exteriorZeroInclude_empty]
      exact hz.1
    · rw [exteriorZeroInclude_nonempty _ hs,map_zero]
  have hCut : cochainTruncate {translationHeadLetter a t} p = p := by
    funext s
    change translationTruncate _ (translationGridCode (Z s)) = translationGridCode (Z s)
    rw [← translationGridCode_nonemptyRows,nonemptyRows_fixed_of_quotientRows_fixed k _ (hQ s)]
  refine ⟨⟨translationCochainsCode_weight μ ⟨Z,hZ⟩,hCut⟩,?_ ,?_⟩
  · funext s
    change exponentIdealProject (singletonPowerGenerators ha k) (p s) = p s
    calc
      _ = exponentIdealProject (singletonPowerGenerators ha k)
          (translationTruncate {translationHeadLetter a t} (translationGridCode (Z s))) :=
        congrArg _ (congrFun hCut s).symm
      _ = translationGridCode (wordRowsProject (quotientRows k) (Z s)) :=
        (translationGridCode_quotientRows ha k (Z s)).symm
      _ = _ := congrArg translationGridCode (hQ s)
  · intro s
    apply (exponentIdealProject_eq_zero _ _).1
    change exponentIdealProject (singletonPowerGenerators ha k) (translationTruncate {translationHeadLetter a t}
      (polynomialTranslationD p s)) = 0
    rw [show polynomialTranslationD p = translationCochainsCode (wordTranslationD Z) from
      (translationCochainsCode_D Z).symm]
    change exponentIdealProject (singletonPowerGenerators ha k) (translationTruncate {translationHeadLetter a t}
      (translationGridCode (wordTranslationD Z s))) = 0
    rw [← translationGridCode_quotientRows ha k]
    by_cases hs : s.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.1 hs
      rw [wordTranslationD_singleton,exteriorZeroInclude_empty,hz.2.2,map_zero]
    · have hDZ := wordTranslationD_mem_torus hZ
      rw [hDZ.1 s hs,map_zero,map_zero]

/-- A highest vector of the truncated translation quotient has a highest lift
with nonempty rows, in the uniform two-tail room range. -/
theorem quotientRows_highest_lift (ha : 0 < a) (k u : ℕ) (μ : Fin t → ℕ)
    (hRoom : 2 * (∑ i, μ i) ≤ (u - t) * a)
    (w : WordEuclidean (Fin (u + k) × Fin a) (t + 1))
    (hw : w ∈ wordClosedRows (quotientRows k)) (hW : WordTailHighest μ w) :
    ∃ z ∈ wordClosedRows nonemptyRows,
      wordRowsProject (quotientRows k) z = w ∧ WordTailHighest μ z := by
  apply wordClosedRows_highest_lift _ _ μ w hW
  let v := u + k
  let S : Set (TranslationAlphabet a t) := {translationHeadLetter a t}
  let G := singletonPowerGenerators (t := t) ha k
  let W := exteriorZeroInclude w
  let p := translationCochainsCode W
  have hW₀ := exteriorZeroInclude_torus μ w hW.1 hw.2.1
  obtain ⟨hp,hProj,hClosed⟩ := quotientRows_polynomial_closed ha k μ w hw hW
  have hS : IsTranslationStable S := by
    intro i c hc
    rw [Set.mem_singleton_iff.1 hc,translationDerivation_head,map_zero]
  have hVan := cutTranslationIdealVanishing_singletonPower ha k u μ hRoom
  obtain ⟨y,hy,hYClosed,hYProj⟩ := cutTranslationIdeal_closed_lift S G hS μ hp hVan hProj hClosed
  obtain ⟨Z,hZ⟩ := translationCochainsCode_mem_torus μ y hy.1
  let z := Z.val ∅
  let l := translationFullContent a v 0 μ ∅
  have hWeightZ : ∀ w, z w ≠ 0 → colouringContent w = l := translationWord_full_content Z ∅
  have hFixedZ (g : gridBlockGroup v a) : wordEuclideanPerm g.val z = z :=
    congrArg (fun Y : WordTranslationVectors (Fin v × Fin a) t => Y ∅) (Z.property.2.2 g)
  have hzCode : translationGridCode z = y ∅ := congrFun hZ ∅
  refine ⟨z,⟨?_,hFixedZ,?_⟩,?_⟩
  · apply translationGridCode_eq_of_weight l _ z
      (wordRowsProject_weight _ hWeightZ) hWeightZ
      (wordRowsProject_fixed _ nonemptyRows_symm hFixedZ) hFixedZ
    rw [translationGridCode_nonemptyRows,hzCode]
    exact congrFun hy.2 ∅
  · intro i
    let D := wordTranslationTorusMap (gridBlockGroup v a) μ 0 Z
    let l' := translationFullContent a v 1 μ {i}
    have hWeightR : ∀ x, wordLie 0 i.succ z x ≠ 0 → colouringContent x = l' := by
      have he := translationWord_full_content D {i}
      change ∀ x, wordTranslationD Z.val {i} x ≠ 0 → colouringContent x = l' at he
      rwa [wordTranslationD_singleton] at he
    have hFixedR (g : gridBlockGroup v a) : wordEuclideanPerm g.val (wordLie 0 i.succ z) =
        wordLie 0 i.succ z := by rw [← wordLie_perm,hFixedZ]
    apply translationGridCode_eq_zero_of_weight l'
      _ (wordRowsProject_weight _ hWeightR) (wordRowsProject_fixed _ nonemptyRows_symm hFixedR)
    rw [translationGridCode_nonemptyRows,← wordTranslationD_singleton Z.val i]
    have he := congrFun hYClosed {i}
    change translationTruncate S (polynomialTranslationD y {i}) = 0 at he
    rw [← hZ,← translationCochainsCode_D] at he
    exact he
  · have hWeightW : ∀ x, w x ≠ 0 → colouringContent x = l := by
      have he := translationWord_full_content
        (show ↥(wordTranslationTorus (gridBlockGroup v a) μ 0) from ⟨W,hW₀⟩) ∅
      rwa [exteriorZeroInclude_empty] at he
    apply translationGridCode_eq_of_weight l _ w (wordRowsProject_weight _ hWeightZ) hWeightW
      (wordRowsProject_fixed _ (quotientRows_symm k) hFixedZ) hw.2.1
    rw [translationGridCode_quotientRows ha k,hzCode]
    have ht : translationTruncate S (y ∅) = y ∅ := congrFun hy.2 ∅
    rw [ht]
    have he := congrFun hYProj ∅
    change exponentIdealProject G (y ∅) = translationGridCode (W ∅) at he
    rw [exteriorZeroInclude_empty] at he
    exact he

end
end Foulkes.FixedScale.Parts
