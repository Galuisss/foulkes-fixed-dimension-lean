import Foulkes.Parts.TranslationHighestCharacter
import Foulkes.Parts.TranslationSingletonWeight

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

noncomputable section

variable {a t r : ℕ}

private theorem headTranslationStable :
    IsTranslationStable ({translationHeadLetter a t} : Set (TranslationAlphabet a t)) := by
  intro i m hm
  rw [Set.mem_singleton_iff.1 hm,translationDerivation_head,map_zero]

private theorem headTranslationVanishing (ha : 0 < a) (v : ℕ) (μ : Fin t → ℕ)
    (h : 2 * (∑ i, μ i) ≤ (v-1)*a) :
    CutTranslationVanishing {translationHeadLetter a t} v μ := by
  simpa [translationForbidden] using cutTranslationVanishing_forbidden ha (∅ : Finset (Fin t)) v μ
    (by simpa using h)

private theorem cutTranslationIdealVanishing_empty (S : Set (TranslationAlphabet a t))
    (v : ℕ) (μ : Fin t → ℕ) :
    CutTranslationIdealVanishing S ∅ v μ := by
  intro q p _ hp _
  have hz : p = 0 := by
    funext s
    apply (Ideal.mem_bot.mp)
    simpa [exponentIdeal] using hp s
  exact ⟨0,isCutTranslationWeight_zero S μ,fun _ => Ideal.zero_mem _,by rw [hz,cutTranslationD_zero]⟩

private theorem exponentIdealProject_empty (p : TranslationPolynomial a t) :
    exponentIdealProject ∅ p = p := by
  ext b
  simp [exponentIdealProject_coeff]

private def translationWeyl (p : P t) (μ : Fin t → ℕ) : ℤ :=
  (((∏ i : Fin t, (1-X i)) * p) * stripAlternant (weightStaircase t)).coeff (stripExponent (youngShifted μ))

private theorem nonemptyRows_highest_finrank (ha : 0 < a) (n : ℕ) (μ : Fin t → ℕ) (hμ : Antitone μ)
    (hRoom : 2 * (∑ i, μ i) ≤ (n-1)*a) :
    (Module.finrank ℂ (wordClosedHighestRows (a := a) (v := n) nonemptyRows μ) : ℤ) =
      translationWeyl (PowerSeries.coeff n (nonemptyParts t a)) μ := by
  unfold translationWeyl youngShifted
  apply wordClosedHighestRows_finrank_coeff _ _ hμ
  intro ν hν
  rw [wordClosedWeightRows_finrank _ _ ∅ _ nonemptyRows_symm (by
    intro z
    rw [exponentIdealProject_empty,translationGridCode_nonemptyRows])]
  rw [cutPolynomialQuotientKernel_coeff _ _ _ _ headTranslationStable (by simp [IsTranslationIdealStable])
    (headTranslationVanishing ha n ν (by simpa [hν] using hRoom))
    (cutTranslationIdealVanishing_empty _ _ _),translationQuotientWeight_nonempty ha]

private theorem quotientRows_highest_finrank (ha : 0 < a) (k u : ℕ) (μ : Fin t → ℕ) (hμ : Antitone μ)
    (hRoom : 2 * (∑ i, μ i) ≤ (u-t)*a) :
    (Module.finrank ℂ (wordClosedHighestRows (a := a) (v := u+k) (quotientRows k) μ) : ℤ) =
      translationWeyl (∑ c : Fin (u+k+1), if c.val < k then plethysmWeight t 1 c.val *
        PowerSeries.coeff (u+k-c.val) (nonSingletons t a) else 0) μ := by
  unfold translationWeyl youngShifted
  apply wordClosedHighestRows_finrank_coeff _ _ hμ
  intro ν hν
  rw [wordClosedWeightRows_finrank _ _ (singletonPowerGenerators ha k) _ (quotientRows_symm k)
    (translationGridCode_quotientRows ha k)]
  have hRoom₁ : 2 * (∑ i, ν i) ≤ (u+k-1)*a := by
    rw [hν]
    by_cases hk : k = 0
    · subst k
      by_cases ht : t = 0
      · subst t
        simp
      · exact hRoom.trans (Nat.mul_le_mul_right a (by omega))
    · exact hRoom.trans (Nat.mul_le_mul_right a (by omega))
  rw [cutPolynomialQuotientKernel_coeff _ _ _ _ headTranslationStable
    (singletonPower_stable ha k _ (fun _ h => h)) (headTranslationVanishing ha _ ν hRoom₁)
    (cutTranslationIdealVanishing_singletonPower ha k u ν (by simpa [hν] using hRoom)),
    translationQuotientWeight_singletonPower ha]

private theorem nonsingletonLayer_nonneg (ha : 0 < a) (u : ℕ) (μ : Fin t → ℕ) (hμ : Antitone μ)
    (hRoom : 2 * (∑ i, μ i) ≤ (u-t)*a) :
    0 ≤ translationWeyl (PowerSeries.coeff (u+1) (nonSingletons t a)) μ := by
  have h := quotientRows_highest_finrank ha 1 u μ hμ hRoom
  rw [sum_eq_single (0 : Fin (u+1+1))] at h
  · simp only [Fin.val_zero,zero_lt_one,ite_true,Nat.sub_zero] at h
    have hOne : plethysmWeight t 1 0 = 1 := completeWeight_zero _
    rw [hOne,one_mul] at h
    rw [← h]
    exact Int.natCast_nonneg _
  · intro c _ hc
    have hne : c.val ≠ 0 := fun h => hc (Fin.ext h)
    rw [ite_eq_right (show ¬ c.val < 1 from by omega)]
  · simp

private theorem translationWeyl_add (p q : P t) (μ : Fin t → ℕ) :
    translationWeyl (p+q) μ = translationWeyl p μ + translationWeyl q μ := by
  simp [translationWeyl,mul_add,add_mul,AddMonoidAlgebra.coeff_add]

private def translationWeylMap (μ : Fin t → ℕ) : P t →+ ℤ :=
  ⟨⟨fun p => translationWeyl p μ,by simp [translationWeyl]⟩,fun p q => translationWeyl_add p q μ⟩

private theorem translationWeyl_plethysmWeight_one (p : P (t+1)) (hp : p.IsSymmetric)
    (μ : Fin (t+1) → ℕ) (hμ : Antitone μ) (k : ℕ) :
    translationWeyl (plethysmWeight (t+1) 1 k * p) μ =
      ∑ ρ ∈ horizontalPredecessors μ k, translationWeyl p ρ := by
  unfold translationWeyl
  rw [plethysmWeight_one_inner]
  let E : P (t+1) := ∏ i : Fin (t+1), (1-X i)
  let Δ := stripAlternant (weightStaircase (t+1))
  have he : E * (hAdams (t+1) 1 k * p) * Δ = hAdams (t+1) 1 k * (E*p*Δ) := by ring
  change (E * (hAdams (t+1) 1 k * p) * Δ).coeff _ = _
  rw [he,coeff_hAdams_mul_symmetric_predecessors _ ((spatialEuler_isSymmetric _).mul hp) _ hμ]

set_option maxHeartbeats 1200000 in
/-- The target increment dominates the sum over every horizontal-strip predecessor
whose nonsingleton layer has the uniform two-tail room. -/
theorem targetLayers_ge_horizontal_tail (x : Configuration r) (j p : ℕ) (hp : 1 ≤ p)
    (hpn : p ≤ j+1) (hRoom : 2*x.tailSize ≤ (p-1-(r+2))*x.a) :
    (∑ c : Fin (j+2), if c.val < j+2-p then
      ∑ ρ ∈ horizontalPredecessors (fun i => x.rows i.succ) c.val, layer x (j+1-c.val) ρ
    else 0) ≤ targetLayers x j := by
  let μ : Fin (r+2) → ℕ := fun i => x.rows i.succ
  have hμ : Antitone μ := fun _ _ h => x.sorted (Fin.succ_le_succ_iff.mpr h)
  have hSum : (∑ i, μ i) = x.tailSize := rfl
  let u := p-1
  let k := j+2-p
  have hnk : u+k = j+1 := by dsimp [u,k]; omega
  have hRoom' : 2*(∑ i, μ i) ≤ (u-(r+2))*x.a := by simpa [u,hSum] using hRoom
  have hRoom₁ : 2*(∑ i, μ i) ≤ j*x.a := hRoom'.trans
    (Nat.mul_le_mul_right _ (by dsimp [u]; omega))
  have ha : 0 < x.a := lt_of_lt_of_le (by decide : 0 < 2) x.a_ge_two
  have hQ := quotientRows_highest_finrank ha k u μ hμ hRoom'
  have hN := nonemptyRows_highest_finrank ha (j+1) μ hμ (by simpa using hRoom₁)
  have hle := quotientRows_highest_finrank_le ha k u μ hRoom'
  rw [hnk] at hQ hle
  have hL : (∑ c : Fin (j+2), if c.val < k then
      ∑ ρ ∈ horizontalPredecessors μ c.val, layer x (j+1-c.val) ρ else 0) =
      (translationWeyl (∑ c : Fin (j+2), if c.val < k then plethysmWeight (r+2) 1 c.val *
        PowerSeries.coeff (j+1-c.val) (nonSingletons (r+2) x.a) else 0) μ : ℝ) := by
    change _ = ((translationWeylMap μ) (∑ c : Fin (j+2), _) : ℝ)
    rw [map_sum,Int.cast_sum]
    apply sum_congr rfl
    intro c _
    by_cases hc : c.val < k
    · rw [ite_eq_left hc,ite_eq_left hc]
      change _ = (translationWeyl _ μ : ℝ)
      rw [translationWeyl_plethysmWeight_one _ (nonSingletons_coeff_isSymmetric _ _ _) μ hμ,Int.cast_sum]
      rfl
    · rw [ite_eq_right hc,ite_eq_right hc,map_zero,Int.cast_zero]
  have hR : targetLayers x j = (translationWeyl (PowerSeries.coeff (j+1) (nonemptyParts (r+2) x.a)) μ : ℝ) := by
    rw [nonsingleton_layers _ _ _ (x.a_ge_two.trans' (by decide : 1 ≤ 2))]
    rfl
  change (∑ c : Fin (j+2), if c.val < k then
    ∑ ρ ∈ horizontalPredecessors μ c.val, layer x (j+1-c.val) ρ else 0) ≤ _
  rw [hL,hR,← hQ,← hN]
  exact_mod_cast hle

/-- A nonsingleton layer in the two-tail room range is a highest-weight multiplicity. -/
theorem layer_nonneg_of_room (x : Configuration r) (v : ℕ) (ρ : Fin (r+2) → ℕ)
    (hv : 1 ≤ v) (hρ : Antitone ρ) (hRoom : 2*(∑ i, ρ i) ≤ (v-1-(r+2))*x.a) :
    0 ≤ layer x v ρ := by
  have h := nonsingletonLayer_nonneg
    (lt_of_lt_of_le (by decide : 0 < 2) x.a_ge_two) (v-1) ρ hρ hRoom
  rw [Nat.sub_add_cancel hv] at h
  change 0 ≤ (translationWeyl (PowerSeries.coeff v (nonSingletons (r+2) x.a)) ρ : ℝ)
  exact_mod_cast h

/-- Every individual layer with a fitting predecessor occurs in the target increment. -/
theorem layer_le_targetLayers_of_room (x : Configuration r) (j v : ℕ) {ρ : Fin (r+2) → ℕ}
    (hv : 1 ≤ v) (hv' : v ≤ j+1)
    (hRoom : 2*x.tailSize ≤ (v-1-(r+2))*x.a)
    (hStrip : Horizontal (fun i => x.rows i.succ) ρ (j+1-v)) :
    layer x v ρ ≤ targetLayers x j := by
  let μ : Fin (r+2) → ℕ := fun i => x.rows i.succ
  let c : Fin (j+2) := ⟨j+1-v,by omega⟩
  let f (d : Fin (j+2)) :=
    if d.val < j+2-v then ∑ ρ ∈ horizontalPredecessors μ d.val, layer x (j+1-d.val) ρ else 0
  have hLayer (u : ℕ) (hu : v ≤ u) (τ : Fin (r+2) → ℕ) {k : ℕ} (hτ : Horizontal μ τ k) :
      0 ≤ layer x u τ := by
    have hτSum : (∑ i, τ i) ≤ x.tailSize := sum_le_sum (fun i _ => hτ.below i)
    have hU : 2 * (∑ i, τ i) ≤ (u-1-(r+2))*x.a := by
      exact ((Nat.mul_le_mul_left 2 hτSum).trans hRoom).trans (Nat.mul_le_mul_right _ (by omega))
    exact layer_nonneg_of_room x u τ (hv.trans hu) hτ.sorted hU
  have hf (d : Fin (j+2)) : 0 ≤ f d := by
    unfold f
    split_ifs with hd
    · exact sum_nonneg (fun τ hτ => hLayer _ (by omega) τ (mem_horizontalPredecessors _ _ _ |>.mp hτ))
    · exact le_rfl
  have hc : c.val < j+2-v := by change j+1-v < j+2-v; omega
  have hR : ρ ∈ horizontalPredecessors μ c.val := (mem_horizontalPredecessors _ _ _).2 hStrip
  have he : j+1-c.val = v := by change j+1-(j+1-v) = v; omega
  have hL : layer x v ρ ≤ f c := by
    unfold f
    rw [ite_eq_left hc,he]
    exact single_le_sum (fun τ hτ => hLayer _ le_rfl τ ((mem_horizontalPredecessors _ _ _).1 hτ)) hR
  exact hL.trans ((single_le_sum (fun d _ => hf d) (mem_univ c)).trans
    (targetLayers_ge_horizontal_tail x j v hv hv' hRoom))

end
end Foulkes.FixedScale.Parts
