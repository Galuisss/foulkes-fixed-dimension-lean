import Foulkes.MarkedBinary.PairJetResidues

namespace Foulkes.MarkedBinary.HermiteJets

open Polynomial Finset
open scoped BigOperators Classical
noncomputable section

variable {K L I : Type*} [Field K] [Field L] [Fintype I]

private def evalLinear (z : K) : K[X] →ₗ[K] K where
  toFun := Polynomial.eval z
  map_add' p q := by simp
  map_smul' c p := by simp

/-- Linear residue functional at a node. -/
def doublePoleResidueLinear (x : I → K) (i : I) : K[X] →ₗ[K] K :=
  let B := deletedNodePolynomial x i
  ((B.eval (x i))^2)⁻¹ • ((evalLinear (x i)).comp Polynomial.derivative) -
    ((2 * B.derivative.eval (x i))/(B.eval (x i))^3) • evalLinear (x i)

@[simp] theorem doublePoleResidueLinear_apply (x : I → K) (i : I) (P : K[X]) :
    doublePoleResidueLinear x i P = doublePoleResidue x P i := by
  simp [doublePoleResidueLinear,doublePoleResidue,evalLinear,div_eq_mul_inv]
  ring

theorem deletedNodePolynomial_map (f : K →+* L) (x : I → K) (i : I) :
    (deletedNodePolynomial x i).map f = deletedNodePolynomial (f ∘ x) i := by
  simp only [deletedNodePolynomial,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,Function.comp_apply]

theorem doublePoleResidue_map (f : K →+* L) (x : I → K) (i : I) (P : K[X]) :
    f (doublePoleResidue x P i) = doublePoleResidue (f ∘ x) (P.map f) i := by
  simp only [doublePoleResidue,← deletedNodePolynomial_map,Polynomial.derivative_map,
    Function.comp_apply,Polynomial.eval_map,Polynomial.eval₂_hom,map_div₀,
    map_sub,map_mul,map_ofNat,map_pow]

theorem deletedNodePolynomial_reindex (σ : Equiv.Perm I) (x : I → K) (i : I) :
    deletedNodePolynomial (x ∘ σ) i = deletedNodePolynomial x (σ i) := by
  unfold deletedNodePolynomial
  refine Finset.prod_bij (fun j _ => σ j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    exact mem_erase.mpr ⟨fun he => (mem_erase.mp hj).1 (σ.injective he),mem_univ _⟩
  · intro j _ k _ h
    exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j,mem_erase.mpr ⟨?_,mem_univ _⟩,σ.apply_symm_apply _⟩
    intro h
    apply (mem_erase.mp hj).1
    rw [← h,σ.apply_symm_apply]

@[simp] theorem doublePoleResidue_reindex (σ : Equiv.Perm I) (x : I → K) (i : I) (P : K[X]) :
    doublePoleResidue (x ∘ σ) P i = doublePoleResidue x P (σ i) := by
  simp [doublePoleResidue,deletedNodePolynomial_reindex]

end
end Foulkes.MarkedBinary.HermiteJets
