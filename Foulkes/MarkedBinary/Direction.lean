import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic

namespace Foulkes.MarkedBinary

open Polynomial
open scoped Polynomial
noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
private theorem chain_identity {n : ℕ} (u : R) (L : ℕ → R[X])
    (h : ∀ k < n, C u * L k + X * L (k+1) = 0) :
    ∀ r k, k+r ≤ n → (C u)^r * L k = (-X)^r * L (k+r) := by
  intro r
  induction r with
  | zero => intro k _; simp
  | succ r ih =>
    intro k hk
    have hlocal : C u * L k = (-X) * L (k+1) := by
      have hz := h k (by omega)
      linear_combination hz
    calc
      _ = (C u)^r * (C u * L k) := by rw [pow_succ, mul_assoc]
      _ = (-X) * ((C u)^r * L (k+1)) := by rw [hlocal]; ring
      _ = _ := by
        rw [ih (k+1) (by omega), ← mul_assoc, ← pow_succ',
          show k+1+r=k+(r+1) by omega]

/-- A polynomial family of binary degree-`n` functionals killing multiplication
by `uX₀+tX₁` is zero if its coordinate degrees in `t` are below `n`.
The relation is written in the homogeneous monomial basis. -/
theorem low_degree_functional_zero {n k : ℕ} (hk : k < n)
    (u : R) (hu : u ≠ 0) (L : ℕ → R[X])
    (degree : ∀ i ≤ n, (L i).natDegree ≤ k)
    (ann : ∀ i < n, C u * L i + X * L (i+1) = 0) :
    ∀ i ≤ n, L i = 0 := by
  have hterm := chain_identity u L ann n 0 (by omega)
  rw [zero_add] at hterm
  have hLn : L n = 0 := by
    by_contra hn
    have hR : (((-X : R[X])^n) * L n).natDegree = n + (L n).natDegree := by
      rw [natDegree_mul (pow_ne_zero _ (neg_ne_zero.mpr X_ne_zero)) hn, natDegree_pow,
        natDegree_neg, natDegree_X, mul_one]
    have hL : (((C u : R[X])^n)*L 0).natDegree ≤ k := by
      apply natDegree_mul_le.trans
      rw [← map_pow, natDegree_C, zero_add]
      exact degree 0 (Nat.zero_le _)
    rw [hterm, hR] at hL
    omega
  intro i hi
  have h := chain_identity u L ann (n-i) i (by omega)
  rw [show i+(n-i)=n by omega, hLn, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (C_ne_zero.mpr hu))

/-- The same cancellation with independent direction coordinates, retaining
all the other parameters in the coefficient ring. -/
theorem low_degree_multivariate_functional_zero {σ : Type*} [DecidableEq σ]
    {n k : ℕ} (hk : k < n) (s t : σ) (hst : s ≠ t)
    (L : ℕ → MvPolynomial σ R)
    (degree : ∀ i ≤ n, (L i).degreeOf t ≤ k)
    (ann : ∀ i < n, MvPolynomial.X s * L i + MvPolynomial.X t * L (i+1) = 0) :
    ∀ i ≤ n, L i = 0 := by
  let A := MvPolynomial {v // v ≠ t} R
  let φ := (MvPolynomial.renameEquiv R (Equiv.optionSubtypeNe t).symm).trans
    (MvPolynomial.optionEquivLeft R {v // v ≠ t})
  let u : A := MvPolynomial.X ⟨s,hst⟩
  have hu : u ≠ 0 := MvPolynomial.X_ne_zero _
  have hs : φ (MvPolynomial.X s) = C u := by
    simp [φ, u, MvPolynomial.renameEquiv_apply, Equiv.optionSubtypeNe_symm_apply, hst]
  have ht : φ (MvPolynomial.X t) = X := by
    simp [φ, MvPolynomial.renameEquiv_apply, Equiv.optionSubtypeNe_symm_apply]
  have hz (i : ℕ) (hi : i ≤ n) : (φ (L i)).natDegree ≤ k := by
    change ((MvPolynomial.optionEquivLeft R {v // v ≠ t})
      (MvPolynomial.rename (Equiv.optionSubtypeNe t).symm (L i))).natDegree ≤ k
    rw [← MvPolynomial.degreeOf_eq_natDegree]
    exact degree i hi
  have hrec (i : ℕ) (hi : i < n) : C u * φ (L i) + X * φ (L (i+1)) = 0 := by
    have h := congrArg φ (ann i hi)
    simpa only [map_add, map_mul, map_zero, hs, ht] using h
  intro i hi
  apply φ.injective
  rw [map_zero]
  exact low_degree_functional_zero hk u hu (fun j => φ (L j)) hz hrec i hi

end
end Foulkes.MarkedBinary
