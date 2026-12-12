import Foulkes.Finite.YoungCauchy
import Foulkes.Finite.Newton

namespace Foulkes.Finite
noncomputable section
open scoped BigOperators

@[simp] theorem youngVandermonde_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (n : ℕ) (x : Fin n → R) :
    f (youngVandermonde n x) = youngVandermonde n (fun i => f (x i)) := by
  induction n with
  | zero => simp [youngVandermonde]
  | succ n ih => simp [youngVandermonde, ih]

/-- Cauchy's identity for a kernel of inverse factors in an integral domain. -/
theorem youngCauchy_inverse_kernel {R : Type*} [CommRing R] [IsDomain R] (n : ℕ)
    (x y : Fin n → R) (Z : Matrix (Fin n) (Fin n) R)
    (hZ : ∀ i j, Z i j * (1 - x i * y j) = 1) :
    Z.det = youngVandermonde n x * youngVandermonde n y * ∏ i, ∏ j, Z i j := by
  classical
  let f : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  have hxy (i j : Fin n) : 1 - f (x i) * f (y j) ≠ 0 := by
    have hn : 1 - x i * y j ≠ 0 := by
      intro h
      have hz := hZ i j
      rw [h, mul_zero] at hz
      exact zero_ne_one hz
    intro hz
    apply hn
    apply hf
    simpa only [map_sub, map_one, map_mul, map_zero] using hz
  have hmap (i j : Fin n) : f (Z i j) = (1 - f (x i) * f (y j))⁻¹ := by
    apply mul_right_cancel₀ (hxy i j)
    rw [inv_mul_cancel₀ (hxy i j)]
    simpa only [map_mul, map_sub, map_one] using congrArg f (hZ i j)
  have hM : f.mapMatrix Z = youngCauchyMatrix (fun i => f (x i)) (fun j => f (y j)) := by
    ext i j
    exact hmap i j
  have hclear : Z.det * youngCauchyDenominator x y =
      youngVandermonde n x * youngVandermonde n y := by
    apply hf
    rw [map_mul, f.map_det, hM, map_mul, youngVandermonde_map, youngVandermonde_map]
    simpa only [youngCauchyDenominator, map_prod, map_sub, map_one, map_mul] using
      youngCauchy_det_mul_denominator n (fun i => f (x i)) (fun j => f (y j)) hxy
  have hprod : youngCauchyDenominator x y * (∏ i, ∏ j, Z i j) = 1 := by
    unfold youngCauchyDenominator
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i hi
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro j hj
    simpa only [mul_comm] using hZ i j
  calc
    Z.det = Z.det * (youngCauchyDenominator x y * (∏ i, ∏ j, Z i j)) := by rw [hprod, mul_one]
    _ = _ := by rw [← mul_assoc, hclear]

/-- Total degree of the Vandermonde product. -/
def youngVandermondeDegree : ℕ → ℕ
  | 0 => 0
  | n + 1 => n + youngVandermondeDegree n

theorem youngVandermonde_scale {R : Type*} [CommRing R] (n : ℕ) (a : R) (x : Fin n → R) :
    youngVandermonde n (fun i => a * x i) =
      a ^ youngVandermondeDegree n * youngVandermonde n x := by
  induction n with
  | zero => simp [youngVandermonde, youngVandermondeDegree]
  | succ n ih =>
    simp only [youngVandermonde, ← mul_sub, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_fin, ih, youngVandermondeDegree, pow_add]
    ring

/-- The recursive product is the standard Vandermonde determinant. -/
theorem youngVandermonde_eq_det {R : Type*} [CommRing R] (n : ℕ) (x : Fin n → R) :
    youngVandermonde n x = (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde]
  induction n with
  | zero => simp [youngVandermonde]
  | succ n ih =>
    simp only [youngVandermonde, Fin.prod_univ_succ, Fin.prod_Ioi_zero,
      Fin.prod_Ioi_succ, ih]

/-- One-variable generating-series form of Cauchy's bialternant identity. -/
theorem youngCauchy_completeSeries {R : Type*} [CommRing R] [IsDomain R]
    (n : ℕ) (x y : Fin n → R) :
    (Matrix.of fun i j => weightGeom (x i * y j)).det =
      (PowerSeries.C (youngVandermonde n x * youngVandermonde n y) *
        completeSeries (fun p : Fin n × Fin n => x p.1 * y p.2)) *
          PowerSeries.X ^ youngVandermondeDegree n := by
  classical
  let X : Fin n → PowerSeries R := fun i => PowerSeries.C (x i)
  let Y : Fin n → PowerSeries R := fun j => PowerSeries.X * PowerSeries.C (y j)
  let Z : Matrix (Fin n) (Fin n) (PowerSeries R) := Matrix.of fun i j => weightGeom (x i * y j)
  have hZ : ∀ i j, Z i j * (1 - X i * Y j) = 1 := by
    intro i j
    simpa [X, Y, Z, map_mul, mul_assoc, mul_comm, mul_left_comm] using weightGeom_mul (x i * y j)
  have h := youngCauchy_inverse_kernel n X Y Z hZ
  have hx : youngVandermonde n X = PowerSeries.C (youngVandermonde n x) :=
    (youngVandermonde_map PowerSeries.C n x).symm
  have hy : youngVandermonde n Y =
      PowerSeries.X ^ youngVandermondeDegree n * PowerSeries.C (youngVandermonde n y) := by
    rw [show Y = (fun j => PowerSeries.X * PowerSeries.C (y j)) from rfl,
      youngVandermonde_scale, ← youngVandermonde_map]
  rw [hx, hy] at h
  simpa [X, Y, Z, completeSeries, Fintype.prod_prod_type, map_mul,
    mul_assoc, mul_comm, mul_left_comm] using h


/-- A finite complete-function form of Cauchy's bialternant identity. -/
theorem youngCauchy_completeWeight {R : Type*} [CommRing R] [IsDomain R]
    (n N : ℕ) (x y : Fin n → R) :
    youngVandermonde n x * youngVandermonde n y *
      completeWeight (fun p : Fin n × Fin n => x p.1 * y p.2) N =
        ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) *
          completeWeight (fun h => x (σ h) * y h) (N + youngVandermondeDegree n) := by
  classical
  have h := congrArg (PowerSeries.coeff (N + youngVandermondeDegree n))
    (youngCauchy_completeSeries n x y)
  rw [PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_C_mul] at h
  unfold completeWeight
  rw [← h, Matrix.det_apply']
  simp only [map_sum, PowerSeries.coeff_intCast_mul]
  rfl


end
end Foulkes.Finite
