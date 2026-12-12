import Foulkes.Parts.TranslationRowsLift

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {v a t : ℕ}

/-- The space of closed row vectors of a prescribed highest tail weight. -/
def wordClosedHighestRows (P : (Fin v → ℕ) → Prop) (μ : Fin t → ℕ) :
    Submodule ℂ (WordEuclidean (Fin v × Fin a) (t+1)) where
  carrier := {z | z ∈ wordClosedRows P ∧ WordTailHighest μ z}
  zero_mem' := ⟨(wordClosedRows P).zero_mem,by simp [WordTailHighest]⟩
  add_mem' := by
    rintro x y ⟨hx,hD,hU⟩ ⟨hy,hD',hU'⟩
    exact ⟨(wordClosedRows P).add_mem hx hy,
      fun i ↦ by rw [map_add,hD i,hD' i,smul_add],
      fun i j hij ↦ by rw [map_add,hU i j hij,hU' i j hij,add_zero]⟩
  smul_mem' := by
    rintro c x ⟨hx,hD,hU⟩
    exact ⟨(wordClosedRows P).smul_mem c hx,
      fun i ↦ by rw [map_smul,hD i,smul_comm c (μ i : ℂ)],
      fun i j hij ↦ by rw [map_smul,hU i j hij,smul_zero]⟩

/-- Exact lifting preserves the highest weight and bounds the quotient multiplicity. -/
theorem quotientRows_highest_finrank_le (ha : 0 < a) (k u : ℕ) (μ : Fin t → ℕ)
    (hRoom : 2 * (∑ i, μ i) ≤ (u-t)*a) :
    Module.finrank ℂ (wordClosedHighestRows (a := a) (v := u+k) (quotientRows k) μ) ≤
      Module.finrank ℂ (wordClosedHighestRows (a := a) (v := u+k) nonemptyRows μ) := by
  let F : ↥(wordClosedHighestRows (v := u+k) (a := a) nonemptyRows μ) →ₗ[ℂ]
      ↥(wordClosedHighestRows (v := u+k) (a := a) (quotientRows k) μ) :=
    (wordRowsProject (quotientRows k)).restrict (fun z hz ↦
      ⟨wordClosedRows_project (fun _ h ↦ h.1) (quotientRows_maskUpward k) (quotientRows_symm k) hz.1,
        fun i ↦ by rw [← wordRowsProject_wordLie, hz.2.1 i, map_smul],
        fun i j hij ↦ by rw [← wordRowsProject_wordLie, hz.2.2 i j hij, map_zero]⟩)
  apply LinearMap.finrank_le_finrank_of_surjective (f := F)
  intro z
  obtain ⟨x,hx,hxz,hHighest⟩ := quotientRows_highest_lift ha k u μ hRoom z.val z.property.1 z.property.2
  exact ⟨⟨x,hx,hHighest⟩,Subtype.ext hxz⟩

end
end Foulkes.FixedScale.Parts
