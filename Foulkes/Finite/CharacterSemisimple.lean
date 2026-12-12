import Foulkes.Finite.CharacterYoung

namespace OAI.Problem346.FiniteCharacter
noncomputable section
open scoped MonoidAlgebra BigOperators
open Representation

variable {G M : Type} [Group G] [AddCommGroup M]
  [Module ℂ M] [Module ℂ[G] M] [IsScalarTower ℂ ℂ[G] M]

/-- Returning from a group-algebra module preserves its original scalar action. -/
def ofModulePrimeAsModuleEquiv :
    (Representation.ofModule' (k := ℂ) (G := G) M).asModule ≃ₗ[ℂ[G]] M where
  toAddEquiv := (Representation.ofModule' (k := ℂ) (G := G) M).asModuleEquiv.toAddEquiv
  map_smul' r x := by
    change (Representation.ofModule' (k := ℂ) (G := G) M).asModuleEquiv (r • x) = _
    rw [Representation.asModuleEquiv_map_smul]
    simp [Representation.ofModule', Representation.asAlgebraHom_def]
    rfl

theorem irreducible_ofModulePrime [IsSimpleModule ℂ[G] M] :
    Representation.IsIrreducible (Representation.ofModule' (k := ℂ) (G := G) M) := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  exact (ofModulePrimeAsModuleEquiv (G := G) (M := M)).isSimpleModule_iff.mpr inferInstance

@[simp] theorem ofModulePrime_apply (g : G) (x : M) :
    Representation.ofModule' (k := ℂ) (G := G) M g x = (MonoidAlgebra.single g (1 : ℂ)) • x := by
  simp [Representation.ofModule', MonoidAlgebra.lift_symm_apply]


/-- A bundled finite-dimensional complex irreducible representation. -/
structure ComplexIrrep (G : Type) [Group G] where
  Carrier : Type
  [addCommGroup : AddCommGroup Carrier]
  [moduleComplex : Module ℂ Carrier]
  [finiteDimensional : FiniteDimensional ℂ Carrier]
  rep : Representation ℂ G Carrier
  [irreducible : Representation.IsIrreducible rep]

attribute [instance] ComplexIrrep.addCommGroup ComplexIrrep.moduleComplex
  ComplexIrrep.finiteDimensional ComplexIrrep.irreducible

/-- Maschke gives an actual finite irreducible character expansion for every
finite-dimensional complex representation; no classification is assumed. -/
theorem representation_equiv_pi_irreducibles {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    ∃ (n : ℕ) (S : Fin n → ComplexIrrep G),
      Nonempty (Representation.Equiv ρ (piRep (fun i => (S i).rep))) := by
  let : Module.Finite ℂ[G] ρ.asModule :=
    Module.Finite.of_restrictScalars_finite ℂ ℂ[G] ρ.asModule
  obtain ⟨n, S, e, hS⟩ :=
    IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp ℂ[G] ρ.asModule
  let (i : Fin n) : IsSimpleModule ℂ[G] (S i) := hS i
  let (i : Fin n) : FiniteDimensional ℂ (S i) :=
    Module.Finite.of_injective ((S i).subtype.restrictScalars ℂ) (S i).subtype_injective
  let τ := fun i : Fin n => Representation.ofModule' (k := ℂ) (G := G) (S i)
  let (i : Fin n) : Representation.IsIrreducible (τ i) := irreducible_ofModulePrime
  let eR := e.trans (DFinsupp.linearEquivFunOnFintype (R := ℂ[G]))
  let eC := ρ.asModuleEquiv.symm.trans (eR.restrictScalars ℂ)
  have eRep : Representation.Equiv ρ (piRep τ) := Representation.Equiv.mk eC (by
    intro g
    apply LinearMap.ext
    intro x
    funext i
    change eR (ρ.asModuleEquiv.symm (ρ g x)) i =
      Representation.ofModule' (k := ℂ) (G := G) (S i) g (eR (ρ.asModuleEquiv.symm x) i)
    rw [ofModulePrime_apply, ρ.asModuleEquiv_symm_map_rho]
    exact congrFun (eR.map_smul (MonoidAlgebra.single g (1 : ℂ))
      (ρ.asModuleEquiv.symm x)) i)
  exact ⟨n, fun i => { Carrier := S i, rep := τ i }, ⟨eRep⟩⟩

/-- Every actual character is a finite sum of actual irreducible characters. -/
theorem character_eq_sum_irreducibles {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    ∃ (n : ℕ) (S : Fin n → ComplexIrrep G), ∀ g, ρ.character g = ∑ i, (S i).rep.character g := by
  obtain ⟨n, S, ⟨e⟩⟩ := representation_equiv_pi_irreducibles ρ
  refine ⟨n, S, fun g => ?_⟩
  exact (congrFun (Representation.char_iso e) g).trans (piRep_character _ g)

end
end OAI.Problem346.FiniteCharacter
