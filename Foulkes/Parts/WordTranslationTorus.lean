import Foulkes.Parts.WordTranslationExact
import Foulkes.Parts.WordTranslationTorusEnergy

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical InnerProductSpace
open Finset

noncomputable section

variable {I : Type} [Fintype I] {t : ℕ}

/-- Position-invariant translation cochains in a fixed torus weight and exterior degree. -/
def wordTranslationTorus (G : Subgroup (Equiv.Perm I)) (μ : Fin t → ℕ) (q : ℕ) :
    Submodule ℂ (WordTranslationVectors I t) where
  carrier := {z |
    (∀ s : Finset (Fin t), s.card ≠ q → z s = 0) ∧
    (∀ i, totalTailOperator wordTailAction i i z = (μ i : ℂ) • z) ∧
    ∀ g : G, exteriorCoeffAction (wordEuclideanPerm g.val) z = z}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    rcases hx with ⟨hGx,hDx,hPx⟩
    rcases hy with ⟨hGy,hDy,hPy⟩
    exact ⟨fun s hs => by change x s + y s = 0; rw [hGx s hs,hGy s hs,add_zero],
      fun i => by rw [map_add,hDx,hDy,smul_add],fun g => by rw [map_add,hPx,hPy]⟩
  smul_mem' := by
    intro a x hx
    rcases hx with ⟨hGx,hDx,hPx⟩
    exact ⟨fun s hs => by change a • x s = 0; rw [hGx s hs,smul_zero],
      fun i => by rw [map_smul,hDx,smul_comm],fun g => by rw [map_smul,hPx]⟩

private theorem commute_apply {F K : Module.End ℂ (WordTranslationVectors I t)} (h : Commute F K)
    (z : WordTranslationVectors I t) : F (K z) = K (F z) :=
  congrArg (fun M : Module.End ℂ (WordTranslationVectors I t) => M z) h.eq

theorem wordTranslationD_mem_torus {G : Subgroup (Equiv.Perm I)} {μ : Fin t → ℕ} {q : ℕ}
    {z : WordTranslationVectors I t} (hz : z ∈ wordTranslationTorus G μ q) :
    wordTranslationD z ∈ wordTranslationTorus G μ (q + 1) := by
  rcases hz with ⟨hG,hD,hP⟩
  refine ⟨fun s hs => ?_, fun i => ?_, fun g => ?_⟩
  · simp only [wordTranslationD, translationDifferential, LinearMap.sum_apply, Module.End.mul_apply,
      WithLp.ofLp_sum, Finset.sum_apply]
    apply sum_eq_zero
    intro i _
    rw [exteriorCreate_apply]
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi, exteriorCoeffAction_apply, hG, map_zero, smul_zero]
      intro h
      exact hs ((card_erase_add_one hi).symm.trans (congrArg (· + 1) h))
    · rw [ite_eq_right hi]
  · rw [commute_apply (wordTailAction_commute_D (I := I) i i),hD,map_smul]
  · rw [commute_apply (wordTranslationD_perm (t := t) g.val),hP]

theorem wordTranslationDAdj_mem_torus {G : Subgroup (Equiv.Perm I)} {μ : Fin t → ℕ} {q : ℕ}
    {z : WordTranslationVectors I t} (hz : z ∈ wordTranslationTorus G μ (q + 1)) :
    wordTranslationDAdj z ∈ wordTranslationTorus G μ q := by
  rcases hz with ⟨hG,hD,hP⟩
  refine ⟨fun s hs => ?_, fun i => ?_, fun g => ?_⟩
  · simp only [wordTranslationDAdj, translationCodifferential, LinearMap.sum_apply, Module.End.mul_apply,
      WithLp.ofLp_sum, Finset.sum_apply]
    apply sum_eq_zero
    intro i _
    rw [exteriorContract_apply]
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi, exteriorCoeffAction_apply, hG, map_zero, smul_zero]
      intro h
      exact hs (Nat.add_right_cancel ((card_insert_of_notMem hi).symm.trans h))
  · rw [commute_apply (wordTailAction_commute_DAdj (I := I) i i),hD,map_smul]
  · rw [commute_apply (wordTranslationDAdj_perm (t := t) g.val),hP]

def wordTranslationTorusMap (G : Subgroup (Equiv.Perm I)) (μ : Fin t → ℕ) (q : ℕ) :
    ↥(wordTranslationTorus G μ q) →ₗ[ℂ] ↥(wordTranslationTorus G μ (q + 1)) :=
  wordTranslationD.restrict (fun _ hz => wordTranslationD_mem_torus hz)

theorem wordTranslation_torus_exact (G : Subgroup (Equiv.Perm I)) (μ : Fin t → ℕ) (q : ℕ)
    (hRoom : 2 * (∑ i, μ i) ≤ Fintype.card I) :
    (wordTranslationTorusMap G μ q).range = (wordTranslationTorusMap G μ (q + 1)).ker := by
  unfold wordTranslationTorusMap
  refine linear_exact_restrict_of_harmonic_eq_zero (wordTranslationD (I := I) (t := t))
    (wordTranslationTorus G μ q) (wordTranslationTorus G μ (q + 1)) (wordTranslationTorus G μ (q + 2))
    _ _ wordTranslationD_sq_zero ?_ ?_
  · rw [wordTranslationD_adjoint]
    exact fun _ hz => wordTranslationDAdj_mem_torus hz
  · rw [wordTranslationD_adjoint]
    intro z hz hc ha
    let head := Fintype.card I + (q + 1) - ∑ i, μ i
    let tail := (∑ i, μ i) - (q + 1)
    have hGap : tail < head := by dsimp only [head,tail]; omega
    apply wordTranslation_torus_harmonic_eq_zero z (Nat.succ_pos _) hz.1 head tail hGap _ hc ha
    intro s w hw
    refine ⟨wordTranslation_head_content_of_diag hz.1 hz.2.1 s w hw, ?_⟩
    have h := wordTranslation_tail_total_of_diag hz.1 hz.2.1 s w hw
    dsimp only [tail]
    omega

end
end Foulkes.FixedScale.Parts
