import Foulkes.Finite.RepresentationExact

namespace OAI.Problem346.FiniteCharacter

noncomputable section
open scoped TensorProduct
open Representation

/-- Place the transposed block group on the original rectangular position set. -/
def transposedBlockHom (a b : ℕ) :
    gridBlockGroup b a →* Equiv.Perm (Fin a × Fin b) :=
  (Equiv.prodComm (Fin b) (Fin a)).permCongrHom.toMonoidHom.comp
    (gridBlockGroup b a).subtype

/-- Both block modules are now genuine representations of the same symmetric group. -/
abbrev transposedBlockModule (a b : ℕ) : Rep ℂ (Equiv.Perm (Fin a × Fin b)) :=
  Rep.ind (transposedBlockHom a b) (Rep.trivial ℂ (gridBlockGroup b a) ℂ)

/-- Reindexing the actual tensor power intertwines the two realizations of the
transposed block action. -/
def transposeBlockTensorEquiv (a b : ℕ) (V : Type)
    [AddCommGroup V] [Module ℂ V] :
    Representation.Equiv
      ((tensorPermutationRep (Fin a × Fin b) V).comp (transposedBlockHom a b))
      (gridBlockTensorRep b a V) :=
  Representation.Equiv.mk
    (PiTensorProduct.reindex ℂ (fun _ : Fin a × Fin b => V)
      (Equiv.prodComm (Fin a) (Fin b))) (by
    intro σ
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro x
    change (PiTensorProduct.reindex ℂ (fun _ : Fin a × Fin b => V)
      (Equiv.prodComm (Fin a) (Fin b)))
      (tensorPermutationRep (Fin a × Fin b) V (transposedBlockHom a b σ)
        (PiTensorProduct.tprod ℂ x)) =
      tensorPermutationRep (Fin b × Fin a) V σ.val
        ((PiTensorProduct.reindex ℂ (fun _ : Fin a × Fin b => V)
          (Equiv.prodComm (Fin a) (Fin b))) (PiTensorProduct.tprod ℂ x))
    simp only [tensorPermutationRep_tprod, PiTensorProduct.reindex_tprod]
    rfl)

/-- Evaluation of the actual transposed induced block module is the opposite
iterated symmetric power in its original symmetric-algebra realization. -/
def transposedPlethysmEvaluationEquiv (a b : ℕ) (V : Type)
    [AddCommGroup V] [Module ℂ V] :
    Coinvariants ((transposedBlockModule a b).ρ.tprod
      (tensorPermutationRep (Fin a × Fin b) V)) ≃ₗ[ℂ] SymPow b (SymPow a V) :=
  (inducedEvaluationEquiv (transposedBlockHom a b)
    (tensorPermutationRep (Fin a × Fin b) V)).trans
      ((coinvariantsLinearEquiv (transposeBlockTensorEquiv a b V)).trans
        (plethysmGridCoinvariantsEquiv b a V).symm)

/-- An injection between the two actual induced block modules yields an injection
between the original plethysm spaces, by exact tensor coinvariant evaluation. -/
theorem plethysm_linear_embedding_of_block_module_embedding (a b : ℕ)
    (f : IntertwiningMap (inducedTrivial (gridBlockGroup a b)).ρ
      (transposedBlockModule a b).ρ) (hf : Function.Injective f)
    (V : Type) [AddCommGroup V] [Module ℂ V] :
    ∃ L : SymPow a (SymPow b V) →ₗ[ℂ] SymPow b (SymPow a V),
      Function.Injective L := by
  let π := tensorPermutationRep (Fin a × Fin b) V
  let E := plethysmInducedEvaluationEquiv a b V
  let F := transposedPlethysmEvaluationEquiv a b V
  let M := Coinvariants.map _ _ (f.rTensor π)
  refine ⟨F.toLinearMap.comp (M.comp E.symm.toLinearMap), ?_⟩
  exact F.injective.comp ((tensor_coinvariants_map_injective π f hf).comp E.symm.injective)


/-- Shapiro followed by the grid quotient identification intertwines linear endomorphisms. -/
theorem plethysmInducedEvaluationEquiv_natural (a b : ℕ) (V : Type)
    [AddCommGroup V] [Module ℂ V] (g : V →ₗ[ℂ] V) :
    (plethysmInducedEvaluationEquiv a b V).toLinearMap.comp
      (Coinvariants.map _ _ ((tensorMapIntertwining (Fin a × Fin b) g).lTensor
        (inducedTrivial (gridBlockGroup a b)).ρ)) =
      (symPowMap a (symPowMap b g)).comp (plethysmInducedEvaluationEquiv a b V).toLinearMap := by
  apply LinearMap.ext
  intro x
  have h := LinearMap.congr_fun (inducedEvaluationEquiv_natural
    (gridBlockGroup a b).subtype (tensorMapIntertwining (Fin a × Fin b) g)) x
  change gridCoinvariantsToPlethysm a b V
    (inducedEvaluationEquiv (gridBlockGroup a b).subtype
      (tensorPermutationRep (Fin a × Fin b) V)
        (Coinvariants.map _ _ ((tensorMapIntertwining (Fin a × Fin b) g).lTensor
          (inducedTrivial (gridBlockGroup a b)).ρ) x)) = _
  rw [show inducedEvaluationEquiv (gridBlockGroup a b).subtype
      (tensorPermutationRep (Fin a × Fin b) V)
        (Coinvariants.map _ _ ((tensorMapIntertwining (Fin a × Fin b) g).lTensor
          (inducedTrivial (gridBlockGroup a b)).ρ) x) =
      gridCoinvariantsMap a b g
        (inducedEvaluationEquiv (gridBlockGroup a b).subtype
          (tensorPermutationRep (Fin a × Fin b) V) x) from h]
  exact LinearMap.congr_fun (gridCoinvariantsToPlethysm_natural a b g) _

theorem plethysmInducedEvaluationEquiv_GL (a b : ℕ) (V : Type)
    [AddCommGroup V] [Module ℂ V] (g : V ≃ₗ[ℂ] V) :
    (plethysmInducedEvaluationEquiv a b V).toLinearMap.comp
      (Coinvariants.map _ _ ((tensorMapIntertwining (Fin a × Fin b) g.toLinearMap).lTensor
        (inducedTrivial (gridBlockGroup a b)).ρ)) =
      (plethysmAction a b g).comp (plethysmInducedEvaluationEquiv a b V).toLinearMap :=
  plethysmInducedEvaluationEquiv_natural a b V g.toLinearMap

@[simp] theorem coinvariantsLinearEquiv_mk {G A B : Type*} [Group G]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {ρ : Representation ℂ G A} {σ : Representation ℂ G B}
    (e : Representation.Equiv ρ σ) (x : A) :
    coinvariantsLinearEquiv e (Coinvariants.mk ρ x) = Coinvariants.mk σ (e x) := rfl

/-- Transposing the position grid commutes with linear maps on every tensor factor. -/
theorem transposeBlockCoinvariants_natural (a b : ℕ) {V W : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W) :
    (coinvariantsLinearEquiv (transposeBlockTensorEquiv a b W)).toLinearMap.comp
      (Coinvariants.map _ _ (restrictIntertwining (transposedBlockHom a b)
        (tensorMapIntertwining (Fin a × Fin b) f))) =
      (gridCoinvariantsMap b a f).comp
        (coinvariantsLinearEquiv (transposeBlockTensorEquiv a b V)).toLinearMap := by
  apply Coinvariants.hom_ext
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change Coinvariants.mk _
    ((PiTensorProduct.reindex ℂ (fun _ : Fin a × Fin b => W)
      (Equiv.prodComm (Fin a) (Fin b)))
      ((PiTensorProduct.map (fun _ => f)) (PiTensorProduct.tprod ℂ x))) =
    Coinvariants.mk _ ((PiTensorProduct.map (fun _ => f))
      ((PiTensorProduct.reindex ℂ (fun _ : Fin a × Fin b => V)
        (Equiv.prodComm (Fin a) (Fin b))) (PiTensorProduct.tprod ℂ x)))
  simp

/-- The transposed evaluation also intertwines the original GL action. -/
theorem transposedPlethysmEvaluationEquiv_natural (a b : ℕ) (V : Type)
    [AddCommGroup V] [Module ℂ V] (g : V →ₗ[ℂ] V) :
    (transposedPlethysmEvaluationEquiv a b V).toLinearMap.comp
      (Coinvariants.map _ _ ((tensorMapIntertwining (Fin a × Fin b) g).lTensor
        (transposedBlockModule a b).ρ)) =
      (symPowMap b (symPowMap a g)).comp
        (transposedPlethysmEvaluationEquiv a b V).toLinearMap := by
  apply LinearMap.ext
  intro x
  have hE := LinearMap.congr_fun (inducedEvaluationEquiv_natural (transposedBlockHom a b)
    (tensorMapIntertwining (Fin a × Fin b) g)) x
  let E := inducedEvaluationEquiv (transposedBlockHom a b)
    (tensorPermutationRep (Fin a × Fin b) V)
  let R := coinvariantsLinearEquiv (transposeBlockTensorEquiv a b V)
  change gridCoinvariantsToPlethysm b a V
    (R (E (Coinvariants.map _ _ ((tensorMapIntertwining (Fin a × Fin b) g).lTensor
      (transposedBlockModule a b).ρ) x))) = _
  rw [show E (Coinvariants.map _ _
      ((tensorMapIntertwining (Fin a × Fin b) g).lTensor
        (transposedBlockModule a b).ρ) x) =
      Coinvariants.map _ _ (restrictIntertwining (transposedBlockHom a b)
        (tensorMapIntertwining (Fin a × Fin b) g)) (E x) from hE]
  have hR := LinearMap.congr_fun (transposeBlockCoinvariants_natural a b g) (E x)
  change gridCoinvariantsToPlethysm b a V
    (R (Coinvariants.map _ _ (restrictIntertwining (transposedBlockHom a b)
      (tensorMapIntertwining (Fin a × Fin b) g)) (E x))) = _
  rw [show R (Coinvariants.map _ _ (restrictIntertwining (transposedBlockHom a b)
      (tensorMapIntertwining (Fin a × Fin b) g)) (E x)) =
      gridCoinvariantsMap b a g (R (E x)) from hR]
  exact LinearMap.congr_fun (gridCoinvariantsToPlethysm_natural b a g) _

theorem transposedPlethysmEvaluationEquiv_GL (a b : ℕ) (V : Type)
    [AddCommGroup V] [Module ℂ V] (g : V ≃ₗ[ℂ] V) :
    (transposedPlethysmEvaluationEquiv a b V).toLinearMap.comp
      (Coinvariants.map _ _ ((tensorMapIntertwining (Fin a × Fin b) g.toLinearMap).lTensor
        (transposedBlockModule a b).ρ)) =
      (plethysmAction b a g).comp
        (transposedPlethysmEvaluationEquiv a b V).toLinearMap :=
  transposedPlethysmEvaluationEquiv_natural a b V g.toLinearMap


/-- The concrete plethysm map obtained by exact evaluation of a block-module map. -/
def blockModulePlethysmMap (a b : ℕ)
    (f : IntertwiningMap (inducedTrivial (gridBlockGroup a b)).ρ
      (transposedBlockModule a b).ρ)
    (V : Type) [AddCommGroup V] [Module ℂ V] :
    SymPow a (SymPow b V) →ₗ[ℂ] SymPow b (SymPow a V) :=
  (transposedPlethysmEvaluationEquiv a b V).toLinearMap.comp
    ((Coinvariants.map _ _ (f.rTensor (tensorPermutationRep (Fin a × Fin b) V))).comp
      (plethysmInducedEvaluationEquiv a b V).symm.toLinearMap)

theorem blockModulePlethysmMap_injective (a b : ℕ)
    (f : IntertwiningMap (inducedTrivial (gridBlockGroup a b)).ρ
      (transposedBlockModule a b).ρ) (hf : Function.Injective f)
    (V : Type) [AddCommGroup V] [Module ℂ V] :
    Function.Injective (blockModulePlethysmMap a b f V) :=
  (transposedPlethysmEvaluationEquiv a b V).injective.comp
    ((tensor_coinvariants_map_injective (tensorPermutationRep (Fin a × Fin b) V) f hf).comp
      (plethysmInducedEvaluationEquiv a b V).symm.injective)

theorem blockModulePlethysmMap_commutes (a b : ℕ)
    (f : IntertwiningMap (inducedTrivial (gridBlockGroup a b)).ρ
      (transposedBlockModule a b).ρ)
    (V : Type) [AddCommGroup V] [Module ℂ V] (g : V ≃ₗ[ℂ] V) :
    (plethysmAction b a g).comp (blockModulePlethysmMap a b f V) =
      (blockModulePlethysmMap a b f V).comp (plethysmAction a b g) := by
  let π := tensorPermutationRep (Fin a × Fin b) V
  let δ := tensorMapIntertwining (Fin a × Fin b) g.toLinearMap
  let E := plethysmInducedEvaluationEquiv a b V
  let F := transposedPlethysmEvaluationEquiv a b V
  let M := Coinvariants.map _ _ (f.rTensor π)
  let Dp := Coinvariants.map _ _ (δ.lTensor (inducedTrivial (gridBlockGroup a b)).ρ)
  let Dq := Coinvariants.map _ _ (δ.lTensor (transposedBlockModule a b).ρ)
  have hM : M.comp Dp = Dq.comp M := by
    dsimp [M, Dp, Dq]
    rw [Coinvariants.map_comp, Coinvariants.map_comp,
      IntertwiningMap.rTensor_comp_lTensor, IntertwiningMap.lTensor_comp_rTensor]
  have hEinv (x : SymPow a (SymPow b V)) :
      E.symm (plethysmAction a b g x) = Dp (E.symm x) := by
    apply E.injective
    have h := (LinearMap.congr_fun (plethysmInducedEvaluationEquiv_GL a b V g)
      (E.symm x)).symm
    change plethysmAction a b g (E (E.symm x)) = E (Dp (E.symm x)) at h
    simpa using h
  apply LinearMap.ext
  intro x
  change plethysmAction b a g (F (M (E.symm x))) =
    F (M (E.symm (plethysmAction a b g x)))
  rw [hEinv]
  have hF : F (Dq (M (E.symm x))) = plethysmAction b a g (F (M (E.symm x))) :=
    LinearMap.congr_fun (transposedPlethysmEvaluationEquiv_GL a b V g) _
  rw [← hF]
  exact congrArg F (LinearMap.congr_fun hM (E.symm x)).symm

/-- An actual symmetric-group injection of block modules produces the precise
GL-equivariant embedding from the original problem, on every complex vector space. -/
theorem glEmbedding_of_block_module_embedding (a b : ℕ)
    (f : IntertwiningMap (inducedTrivial (gridBlockGroup a b)).ρ
      (transposedBlockModule a b).ρ) (hf : Function.Injective f)
    (V : Type) [AddCommGroup V] [Module ℂ V] :
    IsGLEquivariantEmbedding a b V (blockModulePlethysmMap a b f V) :=
  isGLEquivariantEmbedding_of_commutes _ (blockModulePlethysmMap_injective a b f hf V)
    (blockModulePlethysmMap_commutes a b f V)


universe u v

/-- Change-of-vector-space compatibility of the actual plethysm actions. -/
theorem plethysmEquiv_action_transport {V : Type u} {W : Type v}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (outer inner : ℕ) (e : V ≃ₗ[ℂ] W) (g : V ≃ₗ[ℂ] V) :
    (symPowEquiv outer (symPowEquiv inner e)).toLinearMap.comp
      (plethysmAction outer inner g) =
      (plethysmAction outer inner (e.symm.trans (g.trans e))).comp
        (symPowEquiv outer (symPowEquiv inner e)).toLinearMap := by
  apply plethysm_linearMap_ext inner outer V
  intro x
  simp

/-- Transport an actual GL embedding along a linear equivalence, across universes. -/
theorem glEmbedding_transport {V : Type u} {W : Type v}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {a b : ℕ} (e : V ≃ₗ[ℂ] W)
    (L : SymPow a (SymPow b W) →ₗ[ℂ] SymPow b (SymPow a W))
    (hL : IsGLEquivariantEmbedding a b W L) :
    ∃ M : SymPow a (SymPow b V) →ₗ[ℂ] SymPow b (SymPow a V),
      IsGLEquivariantEmbedding a b V M := by
  let E := symPowEquiv a (symPowEquiv b e)
  let F := symPowEquiv b (symPowEquiv a e)
  let M := F.symm.toLinearMap.comp (L.comp E.toLinearMap)
  obtain ⟨hinj, hcomm⟩ := (isGLEquivariantEmbedding_iff_intertwining L).mp hL
  refine ⟨M, isGLEquivariantEmbedding_of_commutes M
    (F.symm.injective.comp (hinj.comp E.injective)) ?_⟩
  intro g
  apply LinearMap.ext
  intro x
  apply F.injective
  have hF := LinearMap.congr_fun (plethysmEquiv_action_transport b a e g)
    (F.symm (L (E x)))
  have hE := LinearMap.congr_fun (plethysmEquiv_action_transport a b e g) x
  have hC := LinearMap.congr_fun (hcomm (e.symm.trans (g.trans e))) (E x)
  change F (plethysmAction b a g (F.symm (L (E x)))) =
    F (F.symm (L (E (plethysmAction a b g x))))
  change F (plethysmAction b a g (F.symm (L (E x)))) =
    plethysmAction b a (e.symm.trans (g.trans e)) (F (F.symm (L (E x)))) at hF
  rw [hF]
  simp only [F.apply_symm_apply]
  change E (plethysmAction a b g x) =
    plethysmAction a b (e.symm.trans (g.trans e)) (E x) at hE
  rw [hE]
  exact hC.symm

/-- The resulting embedding holds for finite-dimensional complex spaces in every
universe, by transport from the coordinate space of a finite basis. -/
theorem exists_glEmbedding_of_block_module_embedding (a b : ℕ)
    (f : IntertwiningMap (inducedTrivial (gridBlockGroup a b)).ρ
      (transposedBlockModule a b).ρ) (hf : Function.Injective f)
    (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ L : SymPow a (SymPow b V) →ₗ[ℂ] SymPow b (SymPow a V),
      IsGLEquivariantEmbedding a b V L := by
  let e := (Module.finBasis ℂ V).equivFun
  exact glEmbedding_transport e (blockModulePlethysmMap a b f (Fin (Module.finrank ℂ V) → ℂ))
    (glEmbedding_of_block_module_embedding a b f hf (Fin (Module.finrank ℂ V) → ℂ))

end
end OAI.Problem346.FiniteCharacter
