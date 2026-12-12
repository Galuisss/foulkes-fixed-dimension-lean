import Foulkes.Finite.YoungOrthogonality

namespace Foulkes.Finite
noncomputable section
open scoped BigOperators Classical

/-- Reciprocal factorial entry, extended by zero to negative degrees. -/
def youngReciprocalFactorial (l k : ℕ) : ℝ :=
  if k ≤ l then ((l - k).factorial : ℝ)⁻¹ else 0

theorem youngReciprocalFactorial_mul_factorial (l k : ℕ) :
    (l.factorial : ℝ) * youngReciprocalFactorial l k = (l.descFactorial k : ℝ) := by
  unfold youngReciprocalFactorial
  by_cases h : k ≤ l
  · rw [ite_eq_left h]
    have hfac : ((l - k).factorial : ℝ) * (l.descFactorial k : ℝ) = (l.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_mul_descFactorial h
    have hn : ((l - k).factorial : ℝ) ≠ 0 := by positivity
    rw [← div_eq_mul_inv]
    apply (div_eq_iff hn).2
    nlinarith [hfac]
  · rw [ite_eq_right h, mul_zero, Nat.descFactorial_of_lt (by omega), Nat.cast_zero]

theorem youngDescFactorial_det (n : ℕ) (l : Fin n → ℕ) :
    ((Matrix.of fun i j : Fin n => (l i).descFactorial (weightStaircase n j) :
      Matrix (Fin n) (Fin n) ℕ).map (Nat.castRingHom ℝ)).det =
        youngDescendingVandermonde n (fun i => (l i : ℝ)) := by
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => (descPochhammer ℝ j.val).eval (l i : ℝ)
  have hm : M.det = youngVandermonde n (fun i => (l i : ℝ)) := by
    rw [youngVandermonde_eq_det]
    exact (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ _
      (fun i => descPochhammer_natDegree ℝ i.val)
      (fun i => monic_descPochhammer ℝ i.val)).symm
  have he : (Matrix.of fun i j : Fin n => (l i).descFactorial (weightStaircase n j) :
      Matrix (Fin n) (Fin n) ℕ).map (Nat.castRingHom ℝ) = M.submatrix id Fin.revPerm := by
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply, id_eq, M,
      descPochhammer_eval_eq_descFactorial]
    have hj : weightStaircase n j = (Fin.rev j).val := by
      unfold weightStaircase
      rw [Fin.val_rev]
      omega
    change ((l i).descFactorial (weightStaircase n j) : ℝ) =
      ((l i).descFactorial (Fin.rev j).val : ℝ)
    rw [hj]
  rw [he, Matrix.det_permute', hm, youngDescendingVandermonde_eq_sign_mul]

theorem youngDescendingVandermonde_eq_reverse {R : Type*} [CommRing R]
    (n : ℕ) (x : Fin n → R) :
    youngDescendingVandermonde n x = youngVandermonde n (fun i => x (Fin.rev i)) := by
  rw [youngVandermonde_eq_det]
  have he : Matrix.vandermonde (fun i => x (Fin.rev i)) =
      (Matrix.vandermonde x).submatrix Fin.revPerm id := by ext i j; rfl
  rw [he, Matrix.det_permute, ← youngVandermonde_eq_det,
    youngDescendingVandermonde_eq_sign_mul]

theorem youngVandermonde_pos (n : ℕ) (x : Fin n → ℝ) (hx : StrictMono x) :
    0 < youngVandermonde n x := by
  rw [youngVandermonde_eq_det, Matrix.det_vandermonde]
  apply Finset.prod_pos
  intro i hi
  apply Finset.prod_pos
  intro j hj
  exact sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))

theorem youngDescendingVandermonde_pos (n : ℕ) (l : Fin n → ℕ) (hl : StrictAnti l) :
    0 < youngDescendingVandermonde n (fun i => (l i : ℝ)) := by
  rw [youngDescendingVandermonde_eq_reverse]
  apply youngVandermonde_pos
  intro a b hab
  have hr : Fin.rev b < Fin.rev a := by
    change (Fin.rev b).val < (Fin.rev a).val
    rw [Fin.val_rev, Fin.val_rev]
    have ha := a.isLt
    have hb := b.isLt
    change a.val < b.val at hab
    omega
  change (l (Fin.rev a) : ℝ) < (l (Fin.rev b) : ℝ)
  exact_mod_cast hl hr

/-- Strict positivity of the Jacobi--Trudi reciprocal-factorial determinant. -/
theorem youngReciprocalFactorial_det_pos (n : ℕ) (l : Fin n → ℕ) (hl : StrictAnti l) :
    0 < (Matrix.of fun i j : Fin n => youngReciprocalFactorial (l i) (weightStaircase n j)).det := by
  let P : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => youngReciprocalFactorial (l i) (weightStaircase n j)
  have he : Matrix.diagonal (fun i => ((l i).factorial : ℝ)) * P =
      (Matrix.of fun i j : Fin n => (l i).descFactorial (weightStaircase n j) :
        Matrix (Fin n) (Fin n) ℕ).map (Nat.castRingHom ℝ) := by
    ext i j
    simp [Matrix.diagonal_mul, P, youngReciprocalFactorial_mul_factorial]
  have hpos := youngDescendingVandermonde_pos n l hl
  rw [← youngDescFactorial_det, ← he, Matrix.det_mul, Matrix.det_diagonal] at hpos
  have hp : 0 < ∏ i : Fin n, ((l i).factorial : ℝ) := by positivity
  exact (mul_pos_iff_of_pos_left hp).mp hpos

end
end Foulkes.Finite
