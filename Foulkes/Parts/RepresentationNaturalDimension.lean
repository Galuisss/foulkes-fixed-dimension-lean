import Foulkes.Finite.CharacterEmbedding

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset Representation OAI.Problem346.FiniteCharacter

noncomputable section

variable {G J K D : Type} [Group G] [Fintype G] [Fintype J] [Fintype K] [Fintype D]
variable {X : J → Type} {Y : K → Type}
variable [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)] [∀ j, FiniteDimensional ℂ (X j)]
variable [∀ k, AddCommGroup (Y k)] [∀ k, Module ℂ (Y k)] [∀ k, FiniteDimensional ℂ (Y k)]

private def piRepInjection (ρ : ∀ j, Representation ℂ G (X j)) (j : J) :
    IntertwiningMap (ρ j) (piRep ρ) where
  toLinearMap := LinearMap.single ℂ X j
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    funext i
    by_cases h : i = j
    · subst i
      simp [piRep_apply]
    · simp [piRep_apply,h]

private def piRepProjection (σ : ∀ k, Representation ℂ G (Y k)) (k : K) :
    IntertwiningMap (piRep σ) (σ k) where
  toLinearMap := LinearMap.proj k
  isIntertwining' _ := rfl

private def piRepMapComponent (ρ : ∀ j, Representation ℂ G (X j)) (σ : ∀ k, Representation ℂ G (Y k))
    (F : IntertwiningMap (piRep ρ) (piRep σ)) (j : J) (k : K) : IntertwiningMap (ρ j) (σ k) :=
  (piRepProjection σ k).comp (F.comp (piRepInjection ρ j))

omit [Fintype G] [Fintype K] [∀ j, FiniteDimensional ℂ (X j)] [∀ k, FiniteDimensional ℂ (Y k)] in
private theorem piRepMapComponent_sum (ρ : ∀ j, Representation ℂ G (X j))
    (σ : ∀ k, Representation ℂ G (Y k)) (F : IntertwiningMap (piRep ρ) (piRep σ))
    (w : ∀ j, X j) (k : K) :
    (F w) k = ∑ j, piRepMapComponent ρ σ F j k (w j) := by
  have he : (∑ j, piRepInjection ρ j (w j)) = w :=
    LinearMap.sum_single_apply X w
  conv_lhs => rw [← he]
  rw [map_sum,Finset.sum_apply]
  rfl

private def piRepMap_subspace (ρ : ∀ j, Representation ℂ G (X j)) (σ : ∀ k, Representation ℂ G (Y k))
    (U : ∀ j, Submodule ℂ (D → X j)) (W : ∀ k, Submodule ℂ (D → Y k))
    (hUW : ∀ j k (f : IntertwiningMap (ρ j) (σ k)) (u : D → X j), u ∈ U j → (fun d => f (u d)) ∈ W k)
    (F : IntertwiningMap (piRep ρ) (piRep σ)) : (∀ j, ↥(U j)) →ₗ[ℂ] ∀ k, ↥(W k) where
  toFun u k := ⟨fun d => F (fun j => (u j).val d) k, by
    have he : (fun d => F (fun j => (u j).val d) k) = ∑ j, (fun d => piRepMapComponent ρ σ F j k ((u j).val d)) := by
      funext d
      rw [Finset.sum_apply,piRepMapComponent_sum]
    rw [he]
    exact (W k).sum_mem (fun j _ => hUW j k _ _ (u j).property)⟩
  map_add' u w := by
    funext k
    apply Subtype.ext
    funext d
    change F ((fun j => (u j).val d) + (fun j => (w j).val d)) k =
      (F (fun j => (u j).val d)) k + (F (fun j => (w j).val d)) k
    rw [map_add,Pi.add_apply]
  map_smul' c u := by
    funext k
    apply Subtype.ext
    funext d
    change F (c • (fun j => (u j).val d)) k = c • (F (fun j => (u j).val d)) k
    rw [map_smul,Pi.smul_apply]

omit [Fintype D] [Fintype G] [Fintype K]
  [∀ j, FiniteDimensional ℂ (X j)] [∀ k, FiniteDimensional ℂ (Y k)] in
private theorem piRepMap_subspace_injective
    (ρ : ∀ j, Representation ℂ G (X j)) (σ : ∀ k, Representation ℂ G (Y k))
    (U : ∀ j, Submodule ℂ (D → X j)) (W : ∀ k, Submodule ℂ (D → Y k))
    (hUW : ∀ j k (f : IntertwiningMap (ρ j) (σ k)) (u : D → X j), u ∈ U j → (fun d => f (u d)) ∈ W k)
    (F : IntertwiningMap (piRep ρ) (piRep σ)) (hF : Function.Injective F) :
    Function.Injective (piRepMap_subspace ρ σ U W hUW F) := by
  intro u w h
  funext j
  apply Subtype.ext
  funext d
  apply congrFun (hF ?_) j
  funext k
  exact congrArg (fun x : ∀ k, ↥(W k) => (x k).val d) h

/-- For families of subspaces preserved by all relevant intertwiners, an equality of
ambient trace characters implies the corresponding equality of subspace dimension sums. -/
theorem finrank_sum_eq_of_character_eq_of_natural
    (ρ : ∀ j, Representation ℂ G (X j)) (σ : ∀ k, Representation ℂ G (Y k))
    (hChar : (piRep ρ).character = (piRep σ).character)
    (U : ∀ j, Submodule ℂ (D → X j)) (W : ∀ k, Submodule ℂ (D → Y k))
    (hUW : ∀ j k (f : IntertwiningMap (ρ j) (σ k)) (u : D → X j), u ∈ U j → (fun d => f (u d)) ∈ W k)
    (hWU : ∀ k j (f : IntertwiningMap (σ k) (ρ j)) (w : D → Y k), w ∈ W k → (fun d => f (w d)) ∈ U j) :
    (∑ j, Module.finrank ℂ (U j)) = ∑ k, Module.finrank ℂ (W k) := by
  obtain ⟨F,hF⟩ := (embedding_iff_characterPairing_le (piRep ρ) (piRep σ)).2
    (fun _ => by rw [hChar])
  obtain ⟨H,hH⟩ := (embedding_iff_characterPairing_le (piRep σ) (piRep ρ)).2
    (fun _ => by rw [hChar])
  rw [← Module.finrank_pi_fintype,← Module.finrank_pi_fintype]
  exact le_antisymm
    (LinearMap.finrank_le_finrank_of_injective (piRepMap_subspace_injective ρ σ U W hUW F hF))
    (LinearMap.finrank_le_finrank_of_injective (piRepMap_subspace_injective σ ρ W U hWU H hH))

end
end Foulkes.FixedScale.Parts
