import Mathlib

namespace Foulkes.Finite
noncomputable section
open scoped BigOperators

/-- The scalar Schur complement at the first coordinate. -/
theorem young_det_succ_schur {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (h00 : M 0 0 ≠ 0) :
    M.det = M 0 0 *
      (Matrix.of fun i j : Fin n => M i.succ j.succ - M i.succ 0 / M 0 0 * M 0 j.succ).det := by
  classical
  let c : Fin (n + 1) → K := Fin.cases 0 (fun i => - M i.succ 0 / M 0 0)
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j => M i j + c i * M 0 j
  have hd : N.det = M.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 rfl (fun _ _ => rfl)
  rw [← hd, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hz (i : Fin n) : N i.succ 0 = 0 := by
    dsimp [N, c]
    field_simp
    ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  congr 1
  · simp [N, c]
  · congr 1
    ext i j
    simp [N, c, sub_eq_add_neg, neg_div]

private theorem youngCauchy_entry {K : Type*} [Field K] (a b c d : K)
    (hab : 1-a*b ≠ 0) (had : 1-a*d ≠ 0) (hcb : 1-c*b ≠ 0) :
    (1-a*b)⁻¹ - (1-a*d)⁻¹ / (1-c*d)⁻¹ * (1-c*b)⁻¹ =
      ((a-c)/(1-a*d)) * (1-a*b)⁻¹ * ((b-d)/(1-c*b)) := by
  simp only [div_inv_eq_mul]
  have hbc : 1-b*c ≠ 0 := by simpa [mul_comm] using hcb
  field_simp [hbc]
  ring

/-- The Cauchy kernel with multiplicative coordinates. -/
def youngCauchyMatrix {K : Type*} [Field K] {n : ℕ} (x y : Fin n → K) :
    Matrix (Fin n) (Fin n) K := Matrix.of fun i j => (1 - x i * y j)⁻¹

theorem youngCauchyMatrix_det_succ {K : Type*} [Field K] {n : ℕ}
    (x y : Fin (n + 1) → K) (hxy : ∀ i j, 1 - x i * y j ≠ 0) :
    (youngCauchyMatrix x y).det =
      (1 - x 0 * y 0)⁻¹ *
        ((∏ i : Fin n, (x i.succ - x 0) / (1 - x i.succ * y 0)) *
          ((∏ j : Fin n, (y j.succ - y 0) / (1 - x 0 * y j.succ)) *
            (youngCauchyMatrix (fun i => x i.succ) (fun j => y j.succ)).det)) := by
  rw [young_det_succ_schur _ (inv_ne_zero (hxy 0 0))]
  have he : (Matrix.of fun i j : Fin n =>
        youngCauchyMatrix x y i.succ j.succ -
          youngCauchyMatrix x y i.succ 0 / youngCauchyMatrix x y 0 0 *
            youngCauchyMatrix x y 0 j.succ) =
      Matrix.diagonal (fun i : Fin n => (x i.succ - x 0) / (1 - x i.succ * y 0)) *
        youngCauchyMatrix (fun i => x i.succ) (fun j => y j.succ) *
          Matrix.diagonal (fun j : Fin n => (y j.succ - y 0) / (1 - x 0 * y j.succ)) := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, youngCauchyMatrix, Matrix.of_apply]
    exact youngCauchy_entry _ _ _ _ (hxy i.succ j.succ) (hxy i.succ 0) (hxy 0 j.succ)
  rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  dsimp [youngCauchyMatrix]
  ring

/-- The Vandermonde product, factored recursively at its first coordinate. -/
def youngVandermonde {K : Type*} [CommRing K] : (n : ℕ) → (Fin n → K) → K
  | 0, _ => 1
  | n + 1, x => (∏ i : Fin n, (x i.succ - x 0)) *
      youngVandermonde n (fun i => x i.succ)

/-- Common denominator of the multiplicative Cauchy kernel. -/
def youngCauchyDenominator {K : Type*} [CommRing K] {n : ℕ} (x y : Fin n → K) : K :=
  ∏ i, ∏ j, (1 - x i * y j)

private theorem youngCauchy_cancel {K : Type*} [Field K]
    (a b c u v t q : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a⁻¹ * ((u / b) * ((v / c) * t)) * ((a * b) * (c * q)) = u * v * (t * q) := by
  field_simp

/-- The multiplicative Cauchy determinant identity with denominators cleared. -/
theorem youngCauchy_det_mul_denominator {K : Type*} [Field K] (n : ℕ)
    (x y : Fin n → K) (hxy : ∀ i j, 1 - x i * y j ≠ 0) :
    (youngCauchyMatrix x y).det * youngCauchyDenominator x y =
      youngVandermonde n x * youngVandermonde n y := by
  induction n with
  | zero => simp [youngCauchyMatrix, youngCauchyDenominator, youngVandermonde]
  | succ n ih =>
    have ht := ih (fun i => x i.succ) (fun j => y j.succ) (fun i j => hxy i.succ j.succ)
    have ha := hxy 0 0
    have hb : (∏ i : Fin n, (1 - x i.succ * y 0)) ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => hxy i.succ 0)
    have hc : (∏ j : Fin n, (1 - x 0 * y j.succ)) ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mpr (fun j _ => hxy 0 j.succ)
    rw [youngCauchyMatrix_det_succ x y hxy]
    simp only [youngCauchyDenominator, Fin.prod_univ_succ,
      Finset.prod_mul_distrib, Finset.prod_div_distrib, youngVandermonde]
    have he :
        (1 - x 0 * y 0)⁻¹ *
          (((∏ i : Fin n, (x i.succ - x 0)) / ∏ i : Fin n, (1 - x i.succ * y 0)) *
            (((∏ j : Fin n, (y j.succ - y 0)) / ∏ j : Fin n, (1 - x 0 * y j.succ)) *
              (youngCauchyMatrix (fun i => x i.succ) (fun j => y j.succ)).det)) *
          ((1 - x 0 * y 0) * (∏ i : Fin n, (1 - x i.succ * y 0)) *
            ((∏ j : Fin n, (1 - x 0 * y j.succ)) *
              ∏ i : Fin n, ∏ j : Fin n, (1 - x i.succ * y j.succ))) =
        (∏ i : Fin n, (x i.succ - x 0)) * (∏ j : Fin n, (y j.succ - y 0)) *
          ((youngCauchyMatrix (fun i => x i.succ) (fun j => y j.succ)).det *
            youngCauchyDenominator (fun i => x i.succ) (fun j => y j.succ)) := by
      exact youngCauchy_cancel _ _ _ _ _ _ _ ha hb hc
    rw [he, ht]
    ring


end
end Foulkes.Finite
