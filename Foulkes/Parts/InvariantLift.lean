import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

namespace Foulkes.FixedScale.Parts

open scoped InnerProductSpace

noncomputable section

variable {V W A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A quotient of a finite-dimensional inner-product representation with
adjoint-closed operators lifts common eigenvectors to its orthogonal section. -/
theorem exists_eigen_preimage_of_inner
    (T : V →ₗ[ℂ] W) (P : A → V →ₗ[ℂ] V) (Q : A → W →ₗ[ℂ] W) (adj : A → A)
    (hT : ∀ (a : A) (u : V), T (P a u) = Q a (T u))
    (hA : ∀ (a : A) (u v : V), ⟪P (adj a) u, v⟫_ℂ = ⟪u, P a v⟫_ℂ)
    (s : Set A) (χ : A → ℂ) (w : W) (hw : w ∈ T.range) (h : ∀ a ∈ s, Q a w = χ a • w) :
    ∃ v : V, T v = w ∧ ∀ a ∈ s, P a v = χ a • v := by
  obtain ⟨u,hu⟩ := hw
  obtain ⟨k,v,hdecomp,_⟩ := Submodule.existsUnique_add_of_isCompl T.ker.isCompl_orthogonal u
  have hv : T v.val = w := by
    have hk := LinearMap.mem_ker.1 k.property
    have hv := congrArg T hdecomp
    rw [map_add, hk, zero_add, hu] at hv
    exact hv
  have hstable (a : A) : P a v.val ∈ T.kerᗮ := by
    apply (Submodule.mem_orthogonal _ _).2
    intro x hx
    rw [← hA]
    apply (Submodule.mem_orthogonal _ _).1 v.property
    apply LinearMap.mem_ker.2
    rw [hT, LinearMap.mem_ker.1 hx, map_zero]
  refine ⟨v.val,hv,fun a ha => ?_⟩
  have hdiff : P a v.val - χ a • v.val ∈ T.ker ⊓ T.kerᗮ := by
    refine ⟨LinearMap.mem_ker.2 ?_, Submodule.sub_mem _ (hstable a) (Submodule.smul_mem _ _ v.property)⟩
    rw [map_sub, hT, map_smul, hv, h a ha, sub_self]
  rw [T.ker.isCompl_orthogonal.inf_eq_bot, Submodule.mem_bot] at hdiff
  exact sub_eq_zero.mp hdiff

end
end Foulkes.FixedScale.Parts
