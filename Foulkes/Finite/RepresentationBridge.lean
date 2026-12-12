import Foulkes.Finite.CharacterBridge
import Foulkes.Upstream.Spanning

namespace OAI.Problem346.FiniteCharacter

noncomputable section
open Representation

universe u
variable {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- The canonical GL representation on the original symmetric-algebra plethysm. -/
def plethysmRepresentation (outer inner : ℕ) :
    Representation ℂ (V ≃ₗ[ℂ] V) (SymPow outer (SymPow inner V)) where
  toFun := plethysmAction outer inner
  map_one' := plethysmAction_refl outer inner
  map_mul' g h := plethysmAction_trans outer inner h g

/-- The monomial prescription determines the canonical action uniquely. -/
theorem isPlethysmAction_iff_eq (outer inner : ℕ) (g : V ≃ₗ[ℂ] V)
    (L : SymPow outer (SymPow inner V) →ₗ[ℂ] SymPow outer (SymPow inner V)) :
    IsPlethysmAction outer inner V g L ↔ L = plethysmAction outer inner g := by
  constructor
  · intro h
    apply plethysm_linearMap_ext inner outer V
    intro x
    exact (h x).trans (plethysmAction_symMonomial outer inner g x).symm
  · rintro rfl
    exact plethysmAction_isPlethysmAction outer inner g

/-- A genuine intertwining injection gives exactly the original GL embedding predicate. -/
theorem isGLEquivariantEmbedding_of_intertwining {a b : ℕ}
    (f : IntertwiningMap (plethysmRepresentation (V := V) a b)
      (plethysmRepresentation (V := V) b a)) (hf : Function.Injective f) :
    IsGLEquivariantEmbedding a b V f.toLinearMap := by
  apply isGLEquivariantEmbedding_of_commutes f.toLinearMap hf
  intro g
  exact (f.isIntertwining' g).symm

/-- The original predicate and the standard representation-theoretic notion coincide. -/
theorem isGLEquivariantEmbedding_iff_intertwining {a b : ℕ}
    (f : SymPow a (SymPow b V) →ₗ[ℂ] SymPow b (SymPow a V)) :
    IsGLEquivariantEmbedding a b V f ↔
      Function.Injective f ∧
      ∀ g : V ≃ₗ[ℂ] V,
        f.comp (plethysmRepresentation a b g) =
          (plethysmRepresentation b a g).comp f := by
  constructor
  · rintro ⟨hf, h⟩
    refine ⟨hf, fun g => ?_⟩
    obtain ⟨Ls, Lt, hs, ht, _, _, hc⟩ := h g
    rw [(isPlethysmAction_iff_eq b a g Ls).mp hs,
      (isPlethysmAction_iff_eq a b g Lt).mp ht] at hc
    exact hc.symm
  · rintro ⟨hf, h⟩
    apply isGLEquivariantEmbedding_of_commutes f hf
    intro g
    exact (h g).symm

theorem exists_glEmbedding_iff_exists_intertwining {a b : ℕ} :
    (∃ f : SymPow a (SymPow b V) →ₗ[ℂ] SymPow b (SymPow a V),
      IsGLEquivariantEmbedding a b V f) ↔
    ∃ f : IntertwiningMap (plethysmRepresentation (V := V) a b)
      (plethysmRepresentation (V := V) b a), Function.Injective f := by
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨hi, he⟩ := (isGLEquivariantEmbedding_iff_intertwining f).mp hf
    exact ⟨⟨f, he⟩, hi⟩
  · rintro ⟨f, hf⟩
    exact ⟨f.toLinearMap, isGLEquivariantEmbedding_of_intertwining f hf⟩

end
end OAI.Problem346.FiniteCharacter
