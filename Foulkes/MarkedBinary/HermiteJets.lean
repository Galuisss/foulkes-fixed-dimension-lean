import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Derivative

namespace Foulkes.MarkedBinary.HermiteJets

open Polynomial Finset
open scoped BigOperators Classical
noncomputable section

variable {K : Type*} [Field K]

/-- The double zero criterion for a polynomial and its first derivative. -/
theorem square_X_sub_C_dvd_of_eval_zero (s : K) (P : K[X])
    (hP : P.eval s = 0) (hD : P.derivative.eval s = 0) : (X-C s)^2 ∣ P := by
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr hP
  have hQ0 : Q.eval s = 0 := by
    rw [hQ,derivative_mul] at hD
    simpa using hD
  obtain ⟨W,hW⟩ := dvd_iff_isRoot.mpr hQ0
  exact ⟨W,by rw [hQ,hW,← mul_assoc,← pow_two]⟩

/-- Hermite values and first derivatives detect polynomials below twice the
number of distinct nodes. -/
theorem zero_of_double_values {ι : Type*} [Fintype ι] (x : ι → K)
    (hx : Function.Injective x) (P : K[X]) (hdeg : P.natDegree < 2*Fintype.card ι)
    (hval : ∀ i, P.eval (x i) = 0) (hder : ∀ i, P.derivative.eval (x i) = 0) :
    P = 0 := by
  by_contra hp
  have hD : (∏ i, (X - C (x i))^2) ∣ P := by
    apply Fintype.prod_dvd_of_coprime
    · intro i j hij
      exact ((pairwise_coprime_X_sub_C hx) hij).pow
    · intro i
      exact square_X_sub_C_dvd_of_eval_zero _ _ (hval i) (hder i)
  have hl := natDegree_le_of_dvd hD hp
  have he : (∏ i, (X-C (x i))^2).natDegree = 2*Fintype.card ι := by
    rw [Finset.prod_pow, natDegree_pow, natDegree_prod]
    · simp [Nat.mul_comm]
    · intro i _
      exact X_sub_C_ne_zero _
  rw [he] at hl
  omega

variable {ι : Type*} [Fintype ι]

/-- The Hermite basis element which prescribes the value at a node. -/
def valueBasis (x : ι → K) (i : ι) : K[X] :=
  (1-C (2*((Lagrange.basis univ x i).derivative.eval (x i))) * (X-C (x i))) *
    Lagrange.basis univ x i ^ 2

/-- The Hermite basis element which prescribes the derivative at a node. -/
def derivativeBasis (x : ι → K) (i : ι) : K[X] :=
  (X-C (x i)) * Lagrange.basis univ x i ^ 2

private theorem eval_lagrange (x : ι → K) (hx : Function.Injective x) (i j : ι) :
    (Lagrange.basis univ x i).eval (x j) = if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j
    simpa using Lagrange.eval_basis_self hx.injOn (mem_univ i)
  · simp [h,Lagrange.eval_basis_of_ne]

theorem valueBasis_value (x : ι → K) (hx : Function.Injective x) (i j : ι) :
    (valueBasis x i).eval (x j) = if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j
    simp [valueBasis,eval_lagrange x hx]
  · simp [valueBasis,eval_lagrange x hx,h]

theorem valueBasis_derivative (x : ι → K) (hx : Function.Injective x) (i j : ι) :
    (valueBasis x i).derivative.eval (x j) = 0 := by
  by_cases h : i=j
  · subst j
    simp only [valueBasis,derivative_mul,derivative_pow,derivative_sub,derivative_C,
      derivative_one,derivative_X,mul_zero,zero_add,one_mul,eval_add,eval_mul,
      eval_sub,eval_C,eval_X,eval_pow,eval_one,sub_self,eval_lagrange x hx,
      ite_true,mul_one,one_pow,sub_zero,eval_zero]
    ring
  · simp [valueBasis,derivative_mul,derivative_pow,eval_lagrange x hx,h]

theorem derivativeBasis_value (x : ι → K) (hx : Function.Injective x) (i j : ι) :
    (derivativeBasis x i).eval (x j) = 0 := by
  by_cases h : i=j
  · subst j
    simp [derivativeBasis]
  · simp [derivativeBasis,eval_lagrange x hx,h]

theorem derivativeBasis_derivative (x : ι → K) (hx : Function.Injective x) (i j : ι) :
    (derivativeBasis x i).derivative.eval (x j) = if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j
    simp [derivativeBasis,derivative_mul,derivative_pow,eval_lagrange x hx]
  · simp [derivativeBasis,derivative_mul,derivative_pow,eval_lagrange x hx,h]

def interpolate (x : ι → K) (v d : ι → K) : K[X] :=
  ∑ i, (C (v i)*valueBasis x i + C (d i)*derivativeBasis x i)

theorem interpolate_value (x : ι → K) (hx : Function.Injective x) (v d : ι → K) (i : ι) :
    (interpolate x v d).eval (x i) = v i := by
  simp [interpolate,Polynomial.eval_finsetSum,valueBasis_value x hx,derivativeBasis_value x hx,mul_ite]

theorem interpolate_derivative (x : ι → K) (hx : Function.Injective x) (v d : ι → K) (i : ι) :
    (interpolate x v d).derivative.eval (x i) = d i := by
  simp [interpolate,Polynomial.eval_finsetSum,derivative_mul, valueBasis_derivative x hx,derivativeBasis_derivative x hx,mul_ite]

private theorem valueBasis_degree_bound (x : ι → K) (hx : Function.Injective x) (i : ι) :
    (valueBasis x i).natDegree ≤ 2*Fintype.card ι-1 := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hb := Lagrange.natDegree_basis hx.injOn (mem_univ i)
  rw [card_univ] at hb
  unfold valueBasis
  have hco : (1-C (2*((Lagrange.basis univ x i).derivative.eval (x i))) * (X-C (x i))).natDegree ≤ 1 := by
    have he := natDegree_sub_le_of_le (p:=(1:K[X])) (show (1:K[X]).natDegree ≤ 0 by simp)
      ((natDegree_C_mul_le (2*((Lagrange.basis univ x i).derivative.eval (x i))) _).trans (le_of_eq (natDegree_X_sub_C (x i))))
    simpa only [max_eq_right (Nat.zero_le 1)] using he
  apply natDegree_mul_le.trans
  rw [natDegree_pow,hb]
  omega

private theorem derivativeBasis_degree_bound (x : ι → K) (hx : Function.Injective x) (i : ι) :
    (derivativeBasis x i).natDegree ≤ 2*Fintype.card ι-1 := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hb := Lagrange.natDegree_basis hx.injOn (mem_univ i)
  rw [card_univ] at hb
  unfold derivativeBasis
  apply natDegree_mul_le.trans
  rw [natDegree_X_sub_C,natDegree_pow,hb]
  omega

theorem interpolate_degree_bound (x : ι → K) (hx : Function.Injective x) (v d : ι → K) :
    (interpolate x v d).natDegree ≤ 2*Fintype.card ι-1 := by
  unfold interpolate
  apply natDegree_sum_le_of_forall_le
  intro i _
  simpa only [max_self] using natDegree_add_le_of_le
    ((natDegree_C_mul_le (v i) _).trans (valueBasis_degree_bound x hx i))
    ((natDegree_C_mul_le (d i) _).trans (derivativeBasis_degree_bound x hx i))

/-- Hermite interpolation on affine nodes over any field. -/
theorem eq_interpolate [Nonempty ι] (x : ι → K) (hx : Function.Injective x)
    (P : K[X]) (hP : P.natDegree < 2*Fintype.card ι) :
    P = interpolate x (fun i => P.eval (x i)) (fun i => P.derivative.eval (x i)) := by
  apply sub_eq_zero.mp
  apply zero_of_double_values x hx
  · apply (natDegree_sub_le _ _).trans_lt
    apply max_lt hP
    exact (interpolate_degree_bound x hx _ _).trans_lt (by have := Fintype.card_pos_iff.mpr ‹Nonempty ι›; omega)
  · intro i
    rw [eval_sub,interpolate_value x hx,sub_self]
  · intro i
    rw [derivative_sub,eval_sub,interpolate_derivative x hx,sub_self]

end
end Foulkes.MarkedBinary.HermiteJets
