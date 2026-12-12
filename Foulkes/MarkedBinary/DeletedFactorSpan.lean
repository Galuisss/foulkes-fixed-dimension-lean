import Foulkes.MarkedBinary.BinarySplit
import Mathlib.LinearAlgebra.Lagrange

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

/-- The binary forms obtained by deleting one of the distinct factors span
the entire space of binary forms of the smaller degree. -/
theorem deleted_binary_factor_span_finset {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (hS : S.Nonempty) (x : ι → K) (hx : Set.InjOn x S)
    (P : MvPolynomial (Fin 2) K) (hP : P.IsHomogeneous (S.card-1)) :
    P ∈ Submodule.span K (Set.range fun i : S => (∏ j ∈ S.erase i.1, (X 0 - C (x j) * X 1) : MvPolynomial (Fin 2) K)) := by
  let e : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := aeval ![Polynomial.X,1]
  let Q := e P
  let U (i : ι) : MvPolynomial (Fin 2) K := ∏ j ∈ S.erase i, (X 0 - C (x j) * X 1)
  let δ (i : ι) := ∏ j ∈ S.erase i, (x i-x j)⁻¹
  let v (i : ι) := Q.eval (x i) * δ i
  have hQ : Q.degree < S.card := by
    have hn : Q.natDegree ≤ S.card-1 := binary_dehomogenize_degree P hP
    have hb := Finset.card_pos.mpr hS
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast (show Q.natDegree < S.card by omega))
  have hL (i : ι) : Lagrange.basis S x i = Polynomial.C (δ i) * e (U i) := by
    rw [Lagrange.basis]
    simp only [Lagrange.basisDivisor, U, δ, e, map_prod, map_sub, map_mul, aeval_X,
      aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    simp only [mul_sub]
    rfl
  have hU (i : ι) (hi : i∈S) : (U i).IsHomogeneous (S.card-1) := by
    have h := IsHomogeneous.prod (S.erase i) (fun j => (X 0 - C (x j) * X 1 : MvPolynomial (Fin 2) K))
      (fun _ => 1) (fun j _ => (isHomogeneous_X K 0).sub (isHomogeneous_C_mul_X (x j) 1))
    simpa [U,card_erase_of_mem hi] using h
  have hsum : (∑ i ∈ S, v i • U i).IsHomogeneous (S.card-1) := by
    apply IsHomogeneous.sum
    intro i hi
    rw [← C_mul']
    exact (hU i hi).C_mul _
  have heq : e P = e (∑ i ∈ S, v i • U i) := by
    have h := Lagrange.eq_interpolate (s:=S) hx hQ
    change Q = e (∑ i ∈ S, v i • U i)
    rw [h,Lagrange.interpolate_apply,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hL, ← C_mul',map_mul]
    have hv : e (C (v i)) = Polynomial.C (v i) := by simp [e]
    rw [hv]
    dsimp only [v]
    rw [map_mul,mul_assoc]
  have hs : P = ∑ i ∈ S, v i • U i := by
    rw [← Polynomial.homogenize_eq_of_isHomogeneous hP (rfl : e P = e P),
      heq, Polynomial.homogenize_eq_of_isHomogeneous hsum
        (rfl : e (∑ i ∈ S, v i • U i) = e (∑ i ∈ S, v i • U i))]
  change P ∈ Submodule.span K (Set.range (fun i : S => U i))
  rw [hs]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)

theorem deleted_binary_factor_span {K : Type*} [Field K] {b : ℕ}
    (hb : 0 < b) (x : Fin b → K) (hx : Function.Injective x)
    (P : MvPolynomial (Fin 2) K) (hP : P.IsHomogeneous (b-1)) :
    P ∈ Submodule.span K (Set.range fun i : Fin b => (∏ j ∈ (univ : Finset (Fin b)).erase i, (X 0 - C (x j) * X 1) : MvPolynomial (Fin 2) K)) := by
  have hp := deleted_binary_factor_span_finset (univ : Finset (Fin b)) ⟨⟨0,hb⟩,mem_univ _⟩ x hx.injOn P
    (by simpa using hP)
  apply Submodule.span_mono _ hp
  rintro _ ⟨⟨i,_⟩,rfl⟩
  refine ⟨i,?_⟩
  apply Finset.prod_congr
  · ext t; simp
  · intro j _; rfl

end
end Foulkes.MarkedBinary
