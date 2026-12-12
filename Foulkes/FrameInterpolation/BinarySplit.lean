module

public import Foulkes.FrameInterpolation.Weight
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public noncomputable section

open scoped BigOperators
open Finset MvPolynomial

namespace Foulkes.FrameInterpolation

variable {K : Type*} [Field K]

/-- A homogeneous binary factor is obtained from the roots of its dehomogenization,
together with the residual powers of the second variable. -/
theorem homogenize_eq_product_linearFactors [IsAlgClosed K] (P : Polynomial K) {n : ℕ}
    (hP : P.natDegree ≤ n) :
    P.homogenize n = C P.leadingCoeff *
      ((P.roots.map (fun r => (X 0 - C r * X 1 : MvPolynomial (Fin 2) K))).prod *
        X 1 ^ (n - P.natDegree)) := by
  let L (r : K) : MvPolynomial (Fin 2) K := X 0 - C r * X 1
  have hL (r : K) : (L r).IsHomogeneous 1 :=
    (isHomogeneous_X _ _).sub (isHomogeneous_C_mul_X _ _)
  have hprod (roots : Multiset K) : (roots.map L).prod.IsHomogeneous roots.card := by
    induction roots using Multiset.induction_on with
    | empty => simp [isHomogeneous_one]
    | @cons r roots ih =>
      simpa only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, Nat.add_comm] using
        (hL r).mul ih
  have hcard := (IsAlgClosed.splits P).natDegree_eq_card_roots
  apply Polynomial.homogenize_eq_of_isHomogeneous
  · change (C P.leadingCoeff * ((P.roots.map L).prod * X 1 ^ (n - P.natDegree))).IsHomogeneous n
    apply IsHomogeneous.C_mul
    have h := (hprod P.roots).mul (isHomogeneous_X_pow (R := K) (1 : Fin 2) (n - P.natDegree))
    rw [← hcard, Nat.add_sub_of_le hP] at h
    exact h
  · let e : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := aeval ![Polynomial.X, 1]
    have eC (r : K) : e (C r) = Polynomial.C r := by simp [e]
    have eX : e (X 1) = 1 := by simp [e]
    have eL (r : K) : e (L r) = Polynomial.X - Polynomial.C r := by simp [L, e]
    change e (C P.leadingCoeff * ((P.roots.map L).prod * X 1 ^ (n - P.natDegree))) = P
    simp only [map_mul, eC, map_pow, eX, one_pow, mul_one, map_multiset_prod, Multiset.map_map,
      Function.comp_def, eL]
    exact (IsAlgClosed.splits P).eq_prod_roots.symm

/-- The two terms of a binomial in two linear forms may be split by factoring its
homogeneous binary polynomial. -/
theorem binomial_eq_product_linearFactors [IsAlgClosed K] {n : ℕ} (η : K) (hn : 0 < n) :
    ∃ roots : Multiset K, roots.card = n ∧
      (X 0 : MvPolynomial (Fin 2) K) ^ n + C η * X 1 ^ n =
        C ((Polynomial.X ^ n + Polynomial.C η).leadingCoeff) *
          (roots.map fun r => X 0 - C r * X 1).prod := by
  let P : Polynomial K := Polynomial.X ^ n + Polynomial.C η
  have hd : P.natDegree = n := by
    have hlt : (Polynomial.C η).natDegree < ((Polynomial.X : Polynomial K) ^ n).natDegree :=
      by simpa using hn
    simp [P, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt]
  have hhom : ((X 0 : MvPolynomial (Fin 2) K) ^ n + C η * X 1 ^ n).IsHomogeneous n :=
    (isHomogeneous_X_pow _ _).add (isHomogeneous_C_mul_X_pow _ _ _)
  have hEq : P.homogenize n = (X 0 : MvPolynomial (Fin 2) K) ^ n + C η * X 1 ^ n := by
    exact Polynomial.homogenize_eq_of_isHomogeneous hhom (by simp [P])
  refine ⟨P.roots, ((IsAlgClosed.splits P).natDegree_eq_card_roots).symm.trans hd, ?_⟩
  rw [← hEq, homogenize_eq_product_linearFactors P hd.le, hd, Nat.sub_self, pow_zero, mul_one]

section TruncatedExponential

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The dehomogenization of a binary factor of the interpolation weight. -/
def truncatedExponential (K : Type*) [Field K] (n : ℕ) : Polynomial K :=
  ∑ q : Fin (n + 1), Polynomial.monomial q ((q.val.factorial : K)⁻¹)

omit [Fintype ι] [DecidableEq ι] in
theorem weightFactor_eq_homogenize (m : ι → ℕ) (i : ι) :
    weightFactor K m i =
      aeval ![Polynomial.C (X i), Polynomial.X] ((truncatedExponential K (m i)).homogenize (m i)) := by
  classical
  rw [truncatedExponential, Polynomial.homogenize_finsetSum, map_sum]
  unfold weightFactor
  apply sum_congr rfl
  intro q _
  rw [← Polynomial.C_mul_X_pow_eq_monomial (a := ((q.val.factorial : K)⁻¹)),
    Polynomial.homogenize_C_mul,
    Polynomial.homogenize_X_pow (Nat.le_of_lt_succ q.is_lt)]
  simp only [map_mul, aeval_C, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  change _ = Polynomial.C (C ((q.val.factorial : K)⁻¹)) *
    (Polynomial.C (X i) ^ (q : ℕ) * Polynomial.X ^ (m i - (q : ℕ)))
  rw [← map_pow, ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial,
    MvPolynomial.C_mul_X_pow_eq_monomial]

omit [Fintype ι] [DecidableEq ι] in
theorem truncatedExponential_natDegree_le (n : ℕ) :
    (truncatedExponential K n).natDegree ≤ n := by
  unfold truncatedExponential
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun q _ =>
    (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ q.is_lt)

omit [Fintype ι] [DecidableEq ι] in
/-- The binary factor occurring in the actual (y,v) specialization splits into linear
forms over an algebraically closed field. -/
theorem weightFactor_eq_product_linearFactors [IsAlgClosed K] (m : ι → ℕ) (i : ι) :
    weightFactor K m i =
      let P := truncatedExponential K (m i)
      Polynomial.C (C P.leadingCoeff) *
        ((P.roots.map (fun r => Polynomial.C (X i) - Polynomial.C (C r) * Polynomial.X)).prod *
          Polynomial.X ^ (m i - P.natDegree)) := by
  let P := truncatedExponential K (m i)
  let a : MvPolynomial (Fin 2) K →ₐ[K] Polynomial (MvPolynomial ι K) :=
    aeval ![Polynomial.C (X i), Polynomial.X]
  have haC (r : K) : a (C r) = Polynomial.C (C r) := by simp [a]
  have ha0 : a (X 0) = Polynomial.C (X i) := by simp [a]
  have ha1 : a (X 1) = Polynomial.X := by simp [a]
  change _ = Polynomial.C (C P.leadingCoeff) *
    ((P.roots.map (fun r => Polynomial.C (X i) - Polynomial.C (C r) * Polynomial.X)).prod *
      Polynomial.X ^ (m i - P.natDegree))
  rw [weightFactor_eq_homogenize]
  change a (P.homogenize (m i)) = _
  rw [homogenize_eq_product_linearFactors P (truncatedExponential_natDegree_le (m i))]
  simp only [map_mul, haC, map_pow, ha1, map_multiset_prod, Multiset.map_map,
    Function.comp_def, map_sub, ha0]

end TruncatedExponential

end Foulkes.FrameInterpolation
