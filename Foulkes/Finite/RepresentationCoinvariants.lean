import Foulkes.Finite.RepresentationBridge
import Foulkes.Upstream.TensorPresentation
import Foulkes.Upstream.SymmetricLift
import Foulkes.Upstream.GeneratorLift
import Mathlib.RepresentationTheory.Coinvariants

namespace OAI.Problem346.FiniteCharacter

noncomputable section
open scoped BigOperators TensorProduct
open Representation

universe u v

/-- The actual permutation representation on tensor positions. -/
def tensorPermutationRep (I : Type*) (V : Type u) [AddCommGroup V] [Module ℂ V] :
    Representation ℂ (Equiv.Perm I) (⨂[ℂ] _ : I, V) where
  toFun σ := (PiTensorProduct.reindex ℂ (fun _ : I => V) σ).toLinearMap
  map_one' := by
    ext x
    change (PiTensorProduct.reindex ℂ (fun _ : I => V) (1 : Equiv.Perm I))
      (PiTensorProduct.tprod ℂ x) = _
    rw [PiTensorProduct.reindex_tprod]
    rfl
  map_mul' σ τ := by
    ext x
    change (PiTensorProduct.reindex ℂ (fun _ : I => V) (σ * τ))
      (PiTensorProduct.tprod ℂ x) =
      (PiTensorProduct.reindex ℂ (fun _ : I => V) σ)
        ((PiTensorProduct.reindex ℂ (fun _ : I => V) τ) (PiTensorProduct.tprod ℂ x))
    simp only [PiTensorProduct.reindex_tprod]
    rfl

@[simp] theorem tensorPermutationRep_tprod (I : Type*) (V : Type u)
    [AddCommGroup V] [Module ℂ V] (σ : Equiv.Perm I) (x : I → V) :
    tensorPermutationRep I V σ (PiTensorProduct.tprod ℂ x) =
      PiTensorProduct.tprod ℂ (fun i => x (σ.symm i)) :=
  PiTensorProduct.reindex_tprod σ x

variable (n : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]

/-- Tensor coinvariants under the full symmetric group on positions. -/
abbrev SymmetricTensorCoinvariants := Coinvariants (tensorPermutationRep (Fin n) V)

def coinvariantMonomial :
    MultilinearMap ℂ (fun _ : Fin n => V) (SymmetricTensorCoinvariants n V) :=
  (Coinvariants.mk (tensorPermutationRep (Fin n) V)).compMultilinearMap
    (PiTensorProduct.tprod ℂ)

theorem coinvariantMonomial_symmetric (σ : Equiv.Perm (Fin n)) (x : Fin n → V) :
    coinvariantMonomial n V (fun i => x (σ i)) = coinvariantMonomial n V x := by
  change Coinvariants.mk _ (PiTensorProduct.tprod ℂ (fun i => x (σ i))) =
    Coinvariants.mk _ (PiTensorProduct.tprod ℂ x)
  simpa using Coinvariants.mk_self_apply (tensorPermutationRep (Fin n) V) σ.symm
    (PiTensorProduct.tprod ℂ x)

def symPowToCoinvariants : SymPow n V →ₗ[ℂ] SymmetricTensorCoinvariants n V :=
  symPowLift (coinvariantMonomial n V) (coinvariantMonomial_symmetric n V)

@[simp] theorem symPowToCoinvariants_monomial (x : Fin n → V) :
    symPowToCoinvariants n V (symMonomial n V x) =
      Coinvariants.mk (tensorPermutationRep (Fin n) V) (PiTensorProduct.tprod ℂ x) :=
  symPowLift_symMonomial _ _ x

def coinvariantsToSymPow : SymmetricTensorCoinvariants n V →ₗ[ℂ] SymPow n V :=
  Coinvariants.lift (tensorPermutationRep (Fin n) V) (tensorToSymPow n V) (by
    intro σ
    ext x
    simp [symMonomial_permute])

@[simp] theorem coinvariantsToSymPow_monomial (x : Fin n → V) :
    coinvariantsToSymPow n V
      (Coinvariants.mk (tensorPermutationRep (Fin n) V) (PiTensorProduct.tprod ℂ x)) =
      symMonomial n V x := by
  simp [coinvariantsToSymPow]

/-- The symmetric-algebra model is genuinely isomorphic to tensor coinvariants. -/
def symPowCoinvariantsEquiv : SymPow n V ≃ₗ[ℂ] SymmetricTensorCoinvariants n V :=
  LinearEquiv.ofLinearMap (symPowToCoinvariants n V) (coinvariantsToSymPow n V) (by
    apply Coinvariants.hom_ext
    ext x
    simp) (by
    apply symPow_linearMap_ext n V
    intro x
    simp)

end
end OAI.Problem346.FiniteCharacter
