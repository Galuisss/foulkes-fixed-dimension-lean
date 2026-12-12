import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

namespace Foulkes.MarkedBinary

open Matrix
open scoped Classical
noncomputable section

variable {R : Type*} [CommRing R]

/-- A maximal minor with the cofactor sign encoded by its top row. -/
def pivotMatrix {n : ℕ} (A : Matrix (Fin n) (Fin (n+1)) R) (i : Fin (n+1)) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Matrix.of (Fin.cons (Pi.single i 1) A)

private theorem pivotMatrix_updateRow {n : ℕ} (A : Matrix (Fin n) (Fin (n+1)) R)
    (i j : Fin (n+1)) : (pivotMatrix A i).updateRow 0 (Pi.single j 1) = pivotMatrix A j := by
  ext k l
  refine Fin.cases ?_ (fun k' => ?_) k
  · simp [pivotMatrix]; rfl
  · simp [pivotMatrix,Matrix.updateRow_ne,Fin.succ_ne_zero]; rfl

private theorem pivotMatrix_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin (n+1)) R)
    (i : Fin (n+1)) (x : Fin (n+1) → R) (hx : A *ᵥ x = 0) :
    pivotMatrix A i *ᵥ x = Pi.single 0 (x i) := by
  funext j
  refine Fin.cases ?_ (fun j' => ?_) j
  · rw [Pi.single_eq_same]
    change Pi.single i 1 ⬝ᵥ x = x i
    rw [single_dotProduct,one_mul]
  · rw [Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
    change (A *ᵥ x) j' = 0
    exact congrFun hx j'

/-- Maximal cofactors of a rectangular matrix are proportional to any
vector in its kernel, with the pivot entries as cross multipliers. -/
theorem pivotMatrix_det_mul {n : ℕ} (A : Matrix (Fin n) (Fin (n+1)) R)
    (i j : Fin (n+1)) (x : Fin (n+1) → R) (hx : A *ᵥ x = 0) :
    (pivotMatrix A i).det * x j = x i * (pivotMatrix A j).det := by
  let P := pivotMatrix A i
  have he := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) R => M *ᵥ x) (adjugate_mul P)
  rw [← Matrix.mulVec_mulVec,pivotMatrix_mulVec A i x hx,smul_mulVec,Matrix.one_mulVec] at he
  have hh := congrFun he j
  rw [Matrix.mulVec_single] at hh
  simp only [Pi.smul_apply,smul_eq_mul] at hh
  change P.adjugate j 0 * x i = _ at hh
  rw [adjugate_apply,pivotMatrix_updateRow] at hh
  simpa only [mul_comm] using hh.symm

/-- In the universal coefficient ring the normalized pivot cofactors
have polynomial coefficients. -/
theorem pivotMatrix_det_dvd_X {n : ℕ} (A : Matrix (Fin n) (Fin (n+1))
      (MvPolynomial (Fin (n+1)) R)) [IsDomain R]
    (i j : Fin (n+1)) (hij : i ≠ j) (hx : A *ᵥ MvPolynomial.X = 0) :
    MvPolynomial.X i ∣ (pivotMatrix A i).det := by
  have h := pivotMatrix_det_mul A i j MvPolynomial.X hx
  have hd : MvPolynomial.X i ∣ (pivotMatrix A i).det * MvPolynomial.X j := by
    rw [h]
    exact dvd_mul_right _ _
  apply ((MvPolynomial.X_prime (i:=i)).dvd_or_dvd hd).resolve_right
  exact fun hd => hij (MvPolynomial.X_dvd_X.mp hd)


/-- A coordinate kernel line normalizes every pivot by the same polynomial. -/
theorem exists_normalized_pivot {σ : Type*} [Nontrivial σ] [IsDomain R] {n : ℕ}
    (A : Matrix (Fin n) (Fin (n+1)) (MvPolynomial σ R))
    (x : Fin (n+1) → MvPolynomial σ R) (c : σ → Fin (n+1))
    (hc : ∀ j, x (c j) = MvPolynomial.X j) (hx : A *ᵥ x = 0) (v : σ) :
    ∃ F : MvPolynomial σ R, ∀ j, (pivotMatrix A (c j)).det = MvPolynomial.X j * F := by
  obtain ⟨w,hvw⟩ := exists_ne v
  have hcross j : (pivotMatrix A (c v)).det * MvPolynomial.X j =
      MvPolynomial.X v * (pivotMatrix A (c j)).det := by
    simpa only [hc] using pivotMatrix_det_mul A (c v) (c j) x hx
  have hd : MvPolynomial.X v ∣ (pivotMatrix A (c v)).det := by
    have h : MvPolynomial.X v ∣ (pivotMatrix A (c v)).det * MvPolynomial.X w := by
      rw [hcross]
      exact dvd_mul_right _ _
    exact ((MvPolynomial.X_prime (i:=v)).dvd_or_dvd h).resolve_right
      (fun hd => hvw (MvPolynomial.X_dvd_X.mp hd).symm)
  obtain ⟨F,hF⟩ := hd
  refine ⟨F,fun j => ?_⟩
  have he := hcross j
  rw [hF,mul_assoc,mul_comm F] at he
  exact (mul_left_cancel₀ (MvPolynomial.X_ne_zero v) he).symm

end
end Foulkes.MarkedBinary
