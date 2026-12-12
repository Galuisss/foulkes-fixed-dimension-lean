import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Matrix Finset

noncomputable section

variable {K : Type*} {n : ℕ}

private def bordered (a : K) (r c : Fin n → K) (B : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cases (Fin.cons a r) (fun i => Fin.cons (c i) (B i)))

@[simp] private theorem bordered_zero_zero (a : K) (r c : Fin n → K) (B : Matrix (Fin n) (Fin n) K) :
    bordered a r c B 0 0 = a := rfl

@[simp] private theorem bordered_zero_succ (a : K) (r c : Fin n → K)
    (B : Matrix (Fin n) (Fin n) K) (j : Fin n) :
    bordered a r c B 0 j.succ = r j := rfl

@[simp] private theorem bordered_succ_zero (a : K) (r c : Fin n → K)
    (B : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    bordered a r c B i.succ 0 = c i := rfl

@[simp] private theorem bordered_succ_succ (a : K) (r c : Fin n → K)
    (B : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    bordered a r c B i.succ j.succ = B i j := rfl

variable [Field K]

private theorem bordered_lower (a : K) (c : Fin n → K) {B : Matrix (Fin n) (Fin n) K}
    (hB : B.IsLowerTriangular) : (bordered a 0 c B).IsLowerTriangular := by
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (lt_irrefl _ hij).elim
  · exact rfl
  · exact (not_lt_of_ge (Fin.zero_le _) hij).elim
  · exact hB (Fin.succ_lt_succ_iff.1 hij)

private theorem bordered_upper (a : K) (r : Fin n → K) {B : Matrix (Fin n) (Fin n) K}
    (hB : B.IsUpperTriangular) : (bordered a r 0 B).IsUpperTriangular := by
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (lt_irrefl _ hij).elim
  · exact (not_lt_of_ge (Fin.zero_le _) hij).elim
  · exact rfl
  · exact hB (Fin.succ_lt_succ_iff.1 hij)

private theorem det_bordered_upper (a : K) (r : Fin n → K) (B : Matrix (Fin n) (Fin n) K) :
    (bordered a r 0 B).det = a * B.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, bordered_zero_zero, bordered_succ_zero,
    Pi.zero_apply, mul_zero, zero_mul, sum_const_zero, add_zero, Fin.succAbove_zero]
  congr 2

private def schurComplement (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of (fun i j => A i.succ j.succ - (A i.succ 0 / A 0 0) * A 0 j.succ)

private def pivotLower (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  bordered 1 0 (fun i => A i.succ 0 / A 0 0) 1

private def pivotUpper (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  bordered (A 0 0) (fun j => A 0 j.succ) 0 (schurComplement A)

private theorem pivotLower_lower (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    (pivotLower A).IsLowerTriangular :=
  bordered_lower _ _ (fun _ _ h => Matrix.one_apply_ne (ne_of_lt h))

private theorem pivotLower_det (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    (pivotLower A).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (pivotLower_lower A)]
  apply prod_eq_one
  intro i _
  cases i using Fin.cases <;> simp [pivotLower]

private theorem eq_pivot_mul (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (ha : A 0 0 ≠ 0) :
    A = pivotLower A * pivotUpper A := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [pivotLower, pivotUpper, bordered_zero_zero, bordered_zero_succ, bordered_succ_zero,
      bordered_succ_succ, Pi.zero_apply, Matrix.one_apply, mul_zero, zero_mul, one_mul, sum_const_zero,
      add_zero]
  · rw [div_mul_cancel₀ _ ha]
  · simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, schurComplement,
      Matrix.of_apply, add_sub_cancel]

private theorem det_eq_pivot_mul (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (ha : A 0 0 ≠ 0) :
    A.det = A 0 0 * (schurComplement A).det := by
  have h := congrArg Matrix.det (eq_pivot_mul A ha)
  rw [Matrix.det_mul, pivotLower_det, one_mul, pivotUpper, det_bordered_upper] at h
  exact h

/-- The leading principal submatrix of a square matrix. -/
def leadingBlock (A : Matrix (Fin n) (Fin n) K) (k : ℕ) (hk : k ≤ n) :
    Matrix (Fin k) (Fin k) K := A.submatrix (Fin.castLE hk) (Fin.castLE hk)

/-- All positive-size leading principal minors are nonzero. -/
def LeadingRegular (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ k, 0 < k → ∀ hk : k ≤ n, (leadingBlock A k hk).det ≠ 0

private theorem leadingRegular_zero {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (h : LeadingRegular A) : A 0 0 ≠ 0 := by
  have he := h 1 (by decide) (by omega)
  rw [Matrix.det_fin_one] at he
  exact he

private theorem leadingRegular_schurComplement {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (h : LeadingRegular A) : LeadingRegular (schurComplement A) := by
  intro k hk hkn hn
  let Q := leadingBlock A (k + 1) (Nat.succ_le_succ hkn)
  have hq : Q 0 0 = A 0 0 := rfl
  have hs : schurComplement Q = leadingBlock (schurComplement A) k hkn := by
    ext i j
    rfl
  have hdet := det_eq_pivot_mul Q (hq ▸ leadingRegular_zero h)
  rw [hs, hn, mul_zero] at hdet
  exact h (k + 1) (by omega) (Nat.succ_le_succ hkn) hdet

private theorem bordered_diagonal_mul (a : K) (r : Fin n → K) (L U : Matrix (Fin n) (Fin n) K) :
    bordered a r 0 (L * U) = bordered 1 0 0 L * bordered a r 0 U := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [Matrix.mul_apply]

/-- A matrix with nonzero leading principal minors admits a lower-upper factorization. -/
theorem exists_lu_of_leadingRegular {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (h : LeadingRegular A) :
    ∃ L U : Matrix (Fin n) (Fin n) K, L.IsLowerTriangular ∧ U.IsUpperTriangular ∧ A = L * U := by
  induction n with
  | zero => exact ⟨0,0,fun {i} => Fin.elim0 i,fun {i} => Fin.elim0 i,Subsingleton.elim _ _⟩
  | succ n ih =>
    obtain ⟨L,U,hL,hU,hS⟩ := ih (schurComplement A) (leadingRegular_schurComplement h)
    refine ⟨pivotLower A * bordered 1 0 0 L, bordered (A 0 0) (fun j => A 0 j.succ) 0 U,
      (pivotLower_lower A).mul (bordered_lower _ _ hL), bordered_upper _ _ hU, ?_⟩
    calc
      A = pivotLower A * pivotUpper A := eq_pivot_mul A (leadingRegular_zero h)
      _ = _ := by rw [pivotUpper, hS, bordered_diagonal_mul, mul_assoc]

/-- Scalar perturbations avoiding any prescribed finite set can make all leading minors nonzero. -/
theorem exists_leadingRegular_scalar_add [Infinite K] (A : Matrix (Fin n) (Fin n) K) (T : Finset K) :
    ∃ z : K, z ∉ T ∧ LeadingRegular (Matrix.scalar _ z + A) := by
  let p (j : Fin (n + 1)) := (-(leadingBlock A j.val (Nat.le_of_lt_succ j.isLt))).charpoly
  let S := univ.biUnion (fun j : Fin (n + 1) => (p j).roots.toFinset)
  obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset (T ∪ S)
  refine ⟨z, fun hz' => hz (mem_union_left _ hz'), ?_⟩
  intro k hk hkn hdet
  let j : Fin (n + 1) := ⟨k,Nat.lt_succ_of_le hkn⟩
  have hp : (p j).eval z = 0 := by
    have he : leadingBlock (Matrix.scalar _ z + A) k hkn = Matrix.scalar _ z + leadingBlock A k hkn := by
      ext i j
      simp [leadingBlock, Matrix.scalar_apply, Matrix.diagonal_apply, (Fin.castLE_injective hkn).eq_iff]
    rw [he] at hdet
    simpa only [p, j, eval_charpoly, sub_neg_eq_add] using hdet
  have hroot : z ∈ (p j).roots :=
    (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).2 hp
  exact hz (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ j,Multiset.mem_toFinset.mpr hroot⟩))

end
end Foulkes.FixedScale.Parts
