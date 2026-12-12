import Foulkes.MarkedBinary.RootResidueWidth
import Foulkes.MarkedBinary.PairJetResidues

namespace Foulkes.MarkedBinary.RootResidues

open Polynomial Finset
open scoped BigOperators Classical
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

abbrev rootFieldMap : RootRing V →+* RootField V := algebraMap _ _

def rootNode (i : V) : RootField V := rootFieldMap (MvPolynomial.X i)

omit [Fintype V] [LinearOrder V] in
theorem rootNode_injective : Function.Injective (rootNode : V → RootField V) :=
  (IsFractionRing.injective (RootRing V) (RootField V)).comp MvPolynomial.X_injective

def deletedRootPolynomial (i : V) : (RootRing V)[X] :=
  ∏ j ∈ univ.erase i, (X-C (MvPolynomial.X j))

theorem deletedRootPolynomial_map (i : V) :
    (deletedRootPolynomial i).map rootFieldMap = HermiteJets.deletedNodePolynomial rootNode i := by
  simp only [deletedRootPolynomial,HermiteJets.deletedNodePolynomial,Polynomial.map_prod,
    Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,rootNode]
  exact Finset.prod_congr (Finset.ext (fun j => by simp)) (fun _ _ => rfl)

theorem deletedRootPolynomial_eval_pow (i : V) :
    ((deletedRootPolynomial i).eval (MvPolynomial.X i))^3 = denominator i := by
  rw [deletedRootPolynomial,Polynomial.eval_prod]
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,← Finset.prod_pow]
  exact Finset.prod_subtype (univ.erase i) (fun j => by simp) _

/-- Common-denominator numerator of the Hermite residue at one root. -/
def residueNumerator (P : (RootRing V)[X]) (i : V) : RootRing V :=
  let B := deletedRootPolynomial i
  let z := MvPolynomial.X i
  P.derivative.eval z * B.eval z - 2*P.eval z*B.derivative.eval z

theorem doublePoleResidue_rootNode (P : (RootRing V)[X]) (i : V) :
    HermiteJets.doublePoleResidue rootNode (P.map rootFieldMap) i =
      rootFieldMap (residueNumerator P i) / rootFieldMap (denominator i) := by
  let B := deletedRootPolynomial i
  let z : RootRing V := MvPolynomial.X i
  have he (C₀ : (RootRing V)[X]) :
      (C₀.map rootFieldMap).eval (rootNode i) = rootFieldMap (C₀.eval z) := by
    rw [Polynomial.eval_map]
    change eval₂ rootFieldMap (rootFieldMap z) C₀ = _
    exact Polynomial.eval₂_hom rootFieldMap z
  unfold HermiteJets.doublePoleResidue residueNumerator
  simp only [← deletedRootPolynomial_map,Polynomial.derivative_map,he,map_sub,map_mul,map_ofNat]
  rw [← deletedRootPolynomial_eval_pow]
  simp only [map_pow]
  have hB : rootFieldMap (B.eval z) ≠ 0 := by
    rw [← he,deletedRootPolynomial_map]
    exact HermiteJets.deletedNodePolynomial_eval_ne_zero rootNode rootNode_injective i
  change rootFieldMap (P.derivative.eval z) / (rootFieldMap (B.eval z))^2 -
      (2*rootFieldMap (P.eval z)*rootFieldMap (B.derivative.eval z)) /
        (rootFieldMap (B.eval z))^3 =
      (rootFieldMap (P.derivative.eval z) * rootFieldMap (B.eval z) -
        2*rootFieldMap (P.eval z)*rootFieldMap (B.derivative.eval z)) / (rootFieldMap (B.eval z))^3
  field_simp [hB]

omit [Fintype V] in
private theorem eval_deleted_root_product_degree {S : Finset V} {i k : V}
    (hi : i ∉ S) (hik : i ≠ k) :
    (∏ j ∈ S, (MvPolynomial.X i-MvPolynomial.X j) : RootRing V).degreeOf k ≤ 1 := by
  rw [MvPolynomial.degreeOf_prod_eq (n:=k) _ _ (fun j hj =>
    (rootDifference_prime (show i ≠ j from fun h => hi (h.symm ▸ hj))).ne_zero)]
  have he (j : V) (hj : j ∈ S) : (MvPolynomial.X i-MvPolynomial.X j : RootRing V).degreeOf k =
      if k=j then 1 else 0 := by
    rw [degreeOf_rootDifference (show i ≠ j from fun h => hi (h.symm ▸ hj))]
    simp [hik.symm]
  rw [Finset.sum_congr rfl he]
  by_cases hk : k ∈ S <;> simp [hk]

theorem degreeOf_deletedRootPolynomial_eval {i k : V} (hik : i ≠ k) :
    ((deletedRootPolynomial i).eval (MvPolynomial.X i)).degreeOf k ≤ 1 := by
  rw [deletedRootPolynomial,Polynomial.eval_prod]
  simpa using eval_deleted_root_product_degree (S:=univ.erase i) (by simp) hik

theorem degreeOf_deletedRootPolynomial_derivative_eval {i k : V} (hik : i ≠ k) :
    ((deletedRootPolynomial i).derivative.eval (MvPolynomial.X i)).degreeOf k ≤ 1 := by
  unfold deletedRootPolynomial
  rw [Polynomial.derivative_prod_finset,Polynomial.eval_finsetSum]
  simp only [derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,
    Polynomial.eval_prod,eval_sub,eval_X,eval_C]
  exact (MvPolynomial.degreeOf_sum_le k _ _).trans (Finset.sup_le (fun j _ =>
    eval_deleted_root_product_degree (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl) hik))

omit [Fintype V] [LinearOrder V] in
/-- Affine polynomials in one root have root degree zero in every other
coordinate. -/
theorem degreeOf_eval_constant_polynomial {i k : V} (hik : i ≠ k) (P : ℂ[X]) :
    ((P.map MvPolynomial.C).eval (MvPolynomial.X i) : RootRing V).degreeOf k = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [Polynomial.eval_map]
  change (Polynomial.aeval (MvPolynomial.X i : RootRing V) P).degreeOf k ≤ 0
  rw [Polynomial.aeval_eq_sum_range]
  refine (MvPolynomial.degreeOf_sum_le k _ _).trans (Finset.sup_le (fun j _ => ?_))
  have he : (P.coeff j • (MvPolynomial.X i)^j : RootRing V) =
      MvPolynomial.C (P.coeff j) * (MvPolynomial.X i)^j := Algebra.smul_def _ _
  rw [he]
  simpa [MvPolynomial.degreeOf_X_pow_of_ne _ hik.symm] using
    MvPolynomial.degreeOf_mul_le k (MvPolynomial.C (P.coeff j) : RootRing V)
      ((MvPolynomial.X i)^j)

theorem degreeOf_residueNumerator_constant {i k : V} (hik : i ≠ k) (P : ℂ[X]) :
    (residueNumerator (P.map MvPolynomial.C) i).degreeOf k ≤ 1 := by
  have h₁ := degreeOf_eval_constant_polynomial hik P
  have h₂ := degreeOf_eval_constant_polynomial hik P.derivative
  have h₃ := degreeOf_deletedRootPolynomial_eval hik
  have h₄ := degreeOf_deletedRootPolynomial_derivative_eval hik
  simp only [residueNumerator, Polynomial.derivative_map]
  rw [sub_eq_add_neg]
  refine (MvPolynomial.degreeOf_add_le k _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.degreeOf_mul_le k _ _).trans (by omega)
  · rw [MvPolynomial.degreeOf_neg]
    refine (MvPolynomial.degreeOf_mul_le k _ _).trans ?_
    have h := MvPolynomial.degreeOf_mul_le k (2 : RootRing V)
      ((P.map MvPolynomial.C).eval (MvPolynomial.X i))
    have hh : (2 : RootRing V).degreeOf k = 0 := by
      rw [show (2 : RootRing V) = MvPolynomial.C (2 : ℂ) by exact (map_ofNat MvPolynomial.C 2).symm]
      simp
    omega

end
end Foulkes.MarkedBinary.RootResidues
