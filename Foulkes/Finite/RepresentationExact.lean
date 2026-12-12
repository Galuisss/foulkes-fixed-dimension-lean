import Foulkes.Finite.RepresentationGridCoinvariants
import Mathlib.RepresentationTheory.Induced
import Mathlib.RepresentationTheory.Maschke

namespace OAI.Problem346.FiniteCharacter

noncomputable section
open scoped TensorProduct
open Representation

variable {G A B C : Type*} [Group G]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C]
  {ρ : Representation ℂ G A} {σ : Representation ℂ G B}

/-- Maschke splits every injective equivariant map over the complex numbers. -/
theorem intertwining_exists_retraction [Finite G]
    (f : IntertwiningMap ρ σ) (hf : Function.Injective f) :
    ∃ r : IntertwiningMap σ ρ, r.comp f = IntertwiningMap.id ρ := by
  let F := IntertwiningMap.equivLinearMapAsModule ρ σ f
  have hF : Function.Injective F := hf
  obtain ⟨r, hr⟩ := MonoidAlgebra.exists_leftInverse_of_injective F
    (LinearMap.ker_eq_bot.mpr hF)
  refine ⟨(IntertwiningMap.equivLinearMapAsModule σ ρ).symm r, ?_⟩
  apply IntertwiningMap.ext
  ext x
  exact LinearMap.congr_fun hr x

/-- Split equivariant injections remain injective after passing to coinvariants. -/
theorem coinvariants_map_injective_of_split
    (f : IntertwiningMap ρ σ) (r : IntertwiningMap σ ρ)
    (hr : r.comp f = IntertwiningMap.id ρ) :
    Function.Injective (Coinvariants.map ρ σ f) := by
  have h : (Coinvariants.map σ ρ r).comp (Coinvariants.map ρ σ f) = LinearMap.id := by
    rw [Coinvariants.map_comp, hr, Coinvariants.map_id]
  exact (show Function.LeftInverse (Coinvariants.map σ ρ r) (Coinvariants.map ρ σ f) from
    fun x => LinearMap.congr_fun h x).injective

/-- In characteristic zero the coinvariant functor preserves equivariant injections. -/
theorem coinvariants_map_injective [Finite G]
    (f : IntertwiningMap ρ σ) (hf : Function.Injective f) :
    Function.Injective (Coinvariants.map ρ σ f) := by
  obtain ⟨r, hr⟩ := intertwining_exists_retraction f hf
  exact coinvariants_map_injective_of_split f r hr

/-- Tensoring a split equivariant injection gives a split equivariant injection. -/
theorem intertwining_rTensor_split (π : Representation ℂ G C)
    (f : IntertwiningMap ρ σ) (r : IntertwiningMap σ ρ)
    (hr : r.comp f = IntertwiningMap.id ρ) :
    (r.rTensor π).comp (f.rTensor π) = IntertwiningMap.id (ρ.tprod π) := by
  apply IntertwiningMap.ext
  apply TensorProduct.ext
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have h := congrArg (fun k : IntertwiningMap ρ ρ => k x) hr
  simpa using congrArg (fun z : A => z ⊗ₜ[ℂ] y) h

/-- Evaluating a finite-group module against an arbitrary tensor representation
preserves injection. This is the exactness needed by the Schur functor. -/
theorem tensor_coinvariants_map_injective [Finite G] (π : Representation ℂ G C)
    (f : IntertwiningMap ρ σ) (hf : Function.Injective f) :
    Function.Injective (Coinvariants.map (ρ.tprod π) (σ.tprod π) (f.rTensor π)) := by
  obtain ⟨r, hr⟩ := intertwining_exists_retraction f hf
  exact coinvariants_map_injective_of_split (f.rTensor π) (r.rTensor π)
    (intertwining_rTensor_split π f r hr)


/-- Representation equivalences induce equivalences of their actual coinvariants. -/
def coinvariantsLinearEquiv (e : Representation.Equiv ρ σ) :
    Coinvariants ρ ≃ₗ[ℂ] Coinvariants σ :=
  LinearEquiv.ofLinearMap (Coinvariants.map ρ σ e.toIntertwiningMap)
    (Coinvariants.map σ ρ e.symm.toIntertwiningMap) (by
      apply Coinvariants.hom_ext
      apply LinearMap.ext
      intro x
      simp) (by
      apply Coinvariants.hom_ext
      apply LinearMap.ext
      intro x
      simp)

/-- The actual induced block permutation module, as an induced trivial module. -/
abbrev inducedTrivial {G : Type} [Group G] (H : Subgroup G) : Rep ℂ G :=
  Rep.ind H.subtype (Rep.trivial ℂ H ℂ)

/-- Shapiro's projection formula for any homomorphism of finite-position groups. -/
def inducedEvaluationEquiv {H G : Type} [Group H] [Group G] (φ : H →* G)
    {T : Type} [AddCommGroup T] [Module ℂ T] (π : Representation ℂ G T) :
    Coinvariants ((Rep.ind φ (Rep.trivial ℂ H ℂ)).ρ.tprod π) ≃ₗ[ℂ]
      Coinvariants (π.comp φ) :=
  (Rep.coinvariantsTensorIndIso φ (Rep.trivial ℂ H ℂ) (Rep.of π)).toLinearEquiv.trans
    (coinvariantsLinearEquiv (Representation.TensorProduct.lid ℂ (π.comp φ)))

/-- Shapiro's projection formula identifies evaluation of the induced block module
with block-group coinvariants of the tensor representation. -/
def inducedTrivialEvaluationEquiv {G : Type} [Group G] (H : Subgroup G)
    {T : Type} [AddCommGroup T] [Module ℂ T] (π : Representation ℂ G T) :
    Coinvariants ((inducedTrivial H).ρ.tprod π) ≃ₗ[ℂ]
      Coinvariants (π.comp H.subtype) :=
  inducedEvaluationEquiv H.subtype π

/-- The actual original plethysm is the evaluation of the induced block module. -/
def plethysmInducedEvaluationEquiv (a b : ℕ) (V : Type)
    [AddCommGroup V] [Module ℂ V] :
    Coinvariants ((inducedTrivial (gridBlockGroup a b)).ρ.tprod
      (tensorPermutationRep (Fin a × Fin b) V)) ≃ₗ[ℂ] SymPow a (SymPow b V) :=
  (inducedTrivialEvaluationEquiv (gridBlockGroup a b)
    (tensorPermutationRep (Fin a × Fin b) V)).trans
      (plethysmGridCoinvariantsEquiv a b V).symm


/-- Restrict an equivariant map along a group homomorphism. -/
def restrictIntertwining {H G : Type*} [Group H] [Group G] (φ : H →* G)
    {T U : Type*} [AddCommGroup T] [Module ℂ T] [AddCommGroup U] [Module ℂ U]
    {π : Representation ℂ G T} {κ : Representation ℂ G U}
    (f : IntertwiningMap π κ) : IntertwiningMap (π.comp φ) (κ.comp φ) where
  toLinearMap := f.toLinearMap
  isIntertwining' h := f.isIntertwining' (φ h)

@[simp] theorem inducedEvaluationEquiv_mk {H G : Type} [Group H] [Group G]
    (φ : H →* G) {T : Type} [AddCommGroup T] [Module ℂ T]
    (π : Representation ℂ G T) (g : G) (c : ℂ) (t : T) :
    inducedEvaluationEquiv φ π
      (Coinvariants.mk _ ((IndV.mk φ (Representation.trivial ℂ H ℂ) g c) ⊗ₜ[ℂ] t)) =
      Coinvariants.mk (π.comp φ) (c • π g t) := by
  change Coinvariants.map _ _
    (Representation.TensorProduct.lid ℂ (π.comp φ)).toIntertwiningMap
    (Rep.coinvariantsTensorIndHom φ (Rep.trivial ℂ H ℂ) (Rep.of π)
      (Rep.coinvariantsTensorMk _ _ (IndV.mk φ _ g c) t)) = _
  rw [Rep.coinvariantsTensorIndHom_mk_tmul_indVMk]
  rfl

/-- The concrete Shapiro evaluation respects every equivariant map on the tensor
factor, hence in particular every commuting GL action. -/
theorem inducedEvaluationEquiv_natural {H G : Type} [Group H] [Group G]
    (φ : H →* G) {T U : Type} [AddCommGroup T] [Module ℂ T]
    [AddCommGroup U] [Module ℂ U]
    {π : Representation ℂ G T} {κ : Representation ℂ G U}
    (f : IntertwiningMap π κ) :
    (inducedEvaluationEquiv φ κ).toLinearMap.comp
      (Coinvariants.map _ _ (f.lTensor (Rep.ind φ (Rep.trivial ℂ H ℂ)).ρ)) =
      (Coinvariants.map _ _ (restrictIntertwining φ f)).comp
        (inducedEvaluationEquiv φ π).toLinearMap := by
  apply Coinvariants.hom_ext
  apply TensorProduct.ext
  apply IndV.hom_ext
  intro g
  apply LinearMap.ext
  intro c
  apply LinearMap.ext
  intro t
  change inducedEvaluationEquiv φ κ
    (Coinvariants.mk _ (IndV.mk φ (Representation.trivial ℂ H ℂ) g c ⊗ₜ[ℂ] f t)) =
      Coinvariants.map _ _ (restrictIntertwining φ f)
        (inducedEvaluationEquiv φ π
          (Coinvariants.mk _ (IndV.mk φ (Representation.trivial ℂ H ℂ) g c ⊗ₜ[ℂ] t)))
  rw [inducedEvaluationEquiv_mk, inducedEvaluationEquiv_mk, Coinvariants.map_mk]
  congr 1
  change c • κ g (f t) = f (c • π g t)
  rw [map_smul]
  exact congrArg (c • ·) (LinearMap.congr_fun (f.isIntertwining' g) t).symm

end
end OAI.Problem346.FiniteCharacter
