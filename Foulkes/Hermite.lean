import Foulkes.Finite.Weights

/-! Hermite reciprocity on the actual weight polynomials of iterated symmetric powers. -/
namespace Foulkes.Finite
noncomputable section
open scoped Classical
open MvPolynomial
variable {R : Type*} [CommRing R]

theorem completeWeight_scale {A : Type*} [Fintype A] (w : A → R) (z : R) (n : ℕ) :
    completeWeight (fun i => z * w i) n = z ^ n * completeWeight w n := by
  rw [completeWeight_eq_sum_piAntidiag, completeWeight_eq_sum_piAntidiag,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    (Finset.mem_piAntidiag.mp hm).1]

theorem completeWeight_succ {d : ℕ} (w : Fin (d+1) → R) (n : ℕ) :
    completeWeight w (n+1) = completeWeight (fun i : Fin d => w i.succ) (n+1) +
      w 0 * completeWeight w n := by
  have h : completeSeries w * (1 - PowerSeries.C (w 0) * PowerSeries.X) =
      completeSeries (fun i : Fin d => w i.succ) := by
    unfold completeSeries
    rw [Fin.prod_univ_succ, mul_right_comm, weightGeom_mul, one_mul]
  have h' := congrArg (PowerSeries.coeff (n+1)) h
  rw [mul_sub, mul_one, ← mul_assoc, mul_comm (completeSeries w) (PowerSeries.C _),
    mul_assoc, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_mul_X] at h'
  exact sub_eq_iff_eq_add.mp h'

def binaryAlphabet (x y : R) (d : ℕ) (i : Fin (d+1)) : R := x^i.val * y^(d-i.val)

theorem completeWeight_binary_swap (x y : R) (d n : ℕ) :
    completeWeight (binaryAlphabet x y d) n = completeWeight (binaryAlphabet y x d) n := by
  rw [← completeWeight_equiv (Fin.revPerm (n := d+1)) (binaryAlphabet y x d)]
  congr 1
  funext i
  simp only [binaryAlphabet, Fin.revPerm_apply, Fin.val_rev]
  rw [show d + 1 - (i.val + 1) = d - i.val by omega,
    Nat.sub_sub_self (show i.val ≤ d by omega), mul_comm]

theorem binary_step (x y : R) (d n : ℕ) :
    completeWeight (binaryAlphabet x y (d+1)) (n+1) =
      x^(n+1) * completeWeight (binaryAlphabet x y d) (n+1) +
      y^(d+1) * completeWeight (binaryAlphabet x y (d+1)) n := by
  rw [completeWeight_succ]
  have hs : (fun i : Fin (d+1) => binaryAlphabet x y (d+1) i.succ) =
      fun i : Fin (d+1) => x * binaryAlphabet x y d i := by
    funext i
    simp only [binaryAlphabet, Fin.val_succ, Nat.add_sub_add_right, pow_succ', mul_assoc]
  rw [hs, completeWeight_scale]
  simp [binaryAlphabet]

theorem binary_reciprocity (x y : R) (d n : ℕ) :
    completeWeight (binaryAlphabet x y d) n = completeWeight (binaryAlphabet x y n) d := by
  have h0 (j : ℕ) : completeWeight (binaryAlphabet x y 0) j = 1 := by
    simp [completeWeight, completeSeries, binaryAlphabet]
  induction d generalizing n with
  | zero => rw [h0, completeWeight_zero]
  | succ d ih =>
    induction n with
    | zero => rw [h0, completeWeight_zero]
    | succ n ih' =>
      rw [binary_step, ih, ih', completeWeight_binary_swap x y (n+1) (d+1),
        binary_step y x, completeWeight_binary_swap y x n d.succ,
        completeWeight_binary_swap y x (n+1) d, add_comm]

def binaryIndex (d : ℕ) : Fin (d+1) ≃ InnerWeights 2 d where
  toFun i := ⟨![i.val, d - i.val], by
    simp only [Finset.mem_piAntidiag, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by omega, by simp⟩⟩
  invFun m := ⟨m.val 0, by
    have h := (Finset.mem_piAntidiag.mp m.property).1
    rw [Fin.sum_univ_two] at h
    omega⟩
  left_inv i := rfl
  right_inv m := by
    have h := (Finset.mem_piAntidiag.mp m.property).1
    rw [Fin.sum_univ_two] at h
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · change d - m.val 0 = m.val 1
      omega

theorem plethysmWeight_binary (d n : ℕ) :
    plethysmWeight 2 d n = completeWeight (binaryAlphabet (X 0) (X 1) d) n := by
  unfold plethysmWeight
  rw [← completeWeight_equiv (binaryIndex d)]
  congr 1
  funext i
  have h (α : Fin 2 → ℕ) :
      (monomial (stripExponent α) 1 : MvPolynomial (Fin 2) ℤ) =
      X 0 ^ α 0 * X 1 ^ α 1 := by
    rw [← Fin.prod_univ_two (fun j => (X j : MvPolynomial (Fin 2) ℤ) ^ α j),
      prod_X_pow]
    congr 2
    ext j
    simp
  exact h (binaryIndex d i).val

theorem hermite_reciprocity (d n : ℕ) : plethysmWeight 2 d n = plethysmWeight 2 n d := by
  rw [plethysmWeight_binary, plethysmWeight_binary, binary_reciprocity]

end
end Foulkes.Finite
