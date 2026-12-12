import Foulkes.FixedComparison
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.LinearAlgebra.Vandermonde

open MeasureTheory
open Foulkes.Finite
open scoped Real

namespace Foulkes.FixedScale

abbrev Angle := AddCircle (2 * Real.pi)

local instance : Fact (0 < (2 : ℝ) * Real.pi) :=
  ⟨mul_pos (by norm_num) Real.pi_pos⟩

noncomputable def angularHaar (ι : Type*) [Fintype ι] : Measure (ι → Angle) :=
  Measure.pi fun _ ↦ AddCircle.haarAddCircle

noncomputable def angularCharacter {ι : Type*} [Fintype ι] (m : ι → ℤ) (x : ι → Angle) : ℂ :=
  ∏ i, fourier (m i) (x i)

theorem integral_angularMonomial (m : ℤ) :
    (∫ x : Angle, fourier m x ∂AddCircle.haarAddCircle) = if m = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 2 * Real.pi) m) 0
  simpa [fourierCoeff, fourier_zero, smul_eq_mul, Pi.single_apply, eq_comm] using h

theorem integral_angularCharacter {ι : Type*} [Fintype ι] (m : ι → ℤ) :
    (∫ x, angularCharacter m x ∂angularHaar ι) = if m = 0 then 1 else 0 := by
  classical
  change (∫ x : ι → Angle, ∏ i, fourier (m i) (x i)
    ∂Measure.pi (fun _ : ι ↦ AddCircle.haarAddCircle)) = _
  rw [integral_fintype_prod_eq_prod]
  simp_rw [integral_angularMonomial]
  by_cases hm : m = 0
  · simp [hm]
  · obtain ⟨i, hi⟩ := (Function.ne_iff.mp hm)
    rw [ite_eq_right hm]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem angularCharacter_continuous {ι : Type*} [Fintype ι] (m : ι → ℤ) :
    Continuous (angularCharacter m) := by
  unfold angularCharacter
  exact continuous_finsetProd _ fun i _ ↦ (fourier (m i)).continuous.comp (continuous_apply i)

theorem angularCharacter_mul {ι : Type*} [Fintype ι] (m n : ι → ℤ) (x : ι → Angle) :
    angularCharacter m x * angularCharacter n x = angularCharacter (m + n) x := by
  unfold angularCharacter
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ fourier_add.symm

theorem angularMonomial_pow (n : ℕ) (x : Angle) : fourier 1 x ^ n = fourier (n : ℤ) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, fourier_add]

noncomputable def angularPoint {ι : Type*} (ρ : ι → ℂ) (x : ι → Angle) (i : ι) : ℂ :=
  ρ i * fourier 1 (x i)

theorem angularPoint_coe {ι : Type*} (ρ : ι → ℂ) (x : ι → ℝ) (i : ι) :
    angularPoint ρ (fun j ↦ (x j : Angle)) i = ρ i * Complex.exp (Complex.I * (x i : ℂ)) := by
  unfold angularPoint
  congr 1
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- Exact multivariate Fourier inversion for a polynomial evaluated at
prescribed radii. The Haar integral selects the indicated monomial. -/
theorem integral_eval₂_angularPoint_mul_character {ι R : Type*} [Fintype ι] [CommSemiring R]
    (f : R →+* ℂ) (p : MvPolynomial ι R) (ρ : ι → ℂ) (k : ι →₀ ℕ) :
    (∫ x, p.eval₂ f (angularPoint ρ x) *
      angularCharacter (fun i ↦ -(k i : ℤ)) x ∂angularHaar ι) =
        f (p.coeff k) * ∏ i, ρ i ^ k i := by
  classical
  let c (m : ι →₀ ℕ) : ℂ := f (p.coeff m) * ∏ i, ρ i ^ m i
  let m₀ (m : ι →₀ ℕ) : ι → ℤ := fun i ↦ (m i : ℤ) - (k i : ℤ)
  have he (x : ι → Angle) :
      p.eval₂ f (angularPoint ρ x) * angularCharacter (fun i ↦ -(k i : ℤ)) x =
        ∑ m ∈ p.support, c m * angularCharacter (m₀ m) x := by
    rw [MvPolynomial.eval₂_eq', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    simp only [angularPoint, mul_pow, Finset.prod_mul_distrib, angularMonomial_pow]
    calc
      _ = c m * (angularCharacter (fun i ↦ (m i : ℤ)) x *
          angularCharacter (fun i ↦ -(k i : ℤ)) x) := by
        unfold c angularCharacter
        ring
      _ = _ := by
        rw [angularCharacter_mul]
        rfl
  let _ : IsFiniteMeasure (angularHaar ι) := by unfold angularHaar; infer_instance
  have hint (m : ι →₀ ℕ) : Integrable (fun x ↦ c m * angularCharacter (m₀ m) x) (angularHaar ι) :=
    (continuous_const.mul (angularCharacter_continuous (m₀ m))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hm (m : ι →₀ ℕ) : m₀ m = 0 ↔ m = k := by
    constructor
    · intro h
      ext i
      have hi := congrFun h i
      change (m i : ℤ) - (k i : ℤ) = 0 at hi
      omega
    · rintro rfl
      ext i
      simp [m₀]
  simp_rw [he]
  rw [integral_finsetSum p.support (fun m _ ↦ hint m)]
  simp_rw [integral_const_mul, integral_angularCharacter, hm, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', c]
  split_ifs with hk
  · rfl
  · have hcoeff : p.coeff k = 0 := by simpa only [MvPolynomial.mem_support_iff, not_not] using hk
    simp [hcoeff]

/-- The actual alternating coefficient of the plethystic character is the
Haar Fourier coefficient of its Weyl numerator. -/
theorem schurMultiplicity_mul_radius_eq_integral {r : ℕ} (n d : ℕ)
    (shape : Fin r → ℕ) (ρ : Fin r → ℂ) :
    (OAI.Problem346.FiniteCharacter.schurMultiplicity n d shape : ℂ) *
        (∏ i, ρ i ^ (shape i + weightStaircase r i)) =
      ∫ θ, (plethysmWeight r d n).eval₂ (Int.castRingHom ℂ) (angularPoint ρ θ) *
        (stripAlternant (weightStaircase r)).eval₂ (Int.castRingHom ℂ) (angularPoint ρ θ) *
        angularCharacter (fun i ↦ -((shape i + weightStaircase r i : ℕ) : ℤ)) θ ∂angularHaar (Fin r) := by
  symm
  have h := integral_eval₂_angularPoint_mul_character (Int.castRingHom ℂ)
    (plethysmWeight r d n * stripAlternant (weightStaircase r)) ρ
    (stripExponent (fun i ↦ shape i + weightStaircase r i))
  simpa only [MvPolynomial.eval₂_mul, stripExponent_apply, Int.coe_castRingHom,
    OAI.Problem346.FiniteCharacter.schurMultiplicity, alternantCoefficient] using h

theorem schurMultiplicity_eq_integral_div_radius {r : ℕ} (n d : ℕ)
    (shape : Fin r → ℕ) (ρ : Fin r → ℂ) (hρ : ∀ i, ρ i ≠ 0) :
    (OAI.Problem346.FiniteCharacter.schurMultiplicity n d shape : ℂ) =
      (∫ θ, (plethysmWeight r d n).eval₂ (Int.castRingHom ℂ) (angularPoint ρ θ) *
        (stripAlternant (weightStaircase r)).eval₂ (Int.castRingHom ℂ) (angularPoint ρ θ) *
        angularCharacter (fun i ↦ -((shape i + weightStaircase r i : ℕ) : ℤ)) θ ∂angularHaar (Fin r)) /
      (∏ i, ρ i ^ (shape i + weightStaircase r i)) :=
  (eq_div_iff (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ pow_ne_zero _ (hρ i)))).2
    (schurMultiplicity_mul_radius_eq_integral n d shape ρ)


private theorem prod_Ioi_eq_prod_ite {r : ℕ} {R : Type*} [CommMonoid R] (f : Fin r → Fin r → R) :
    (∏ i, ∏ j ∈ Finset.Ioi i, f i j) = ∏ i, ∏ j, if i < j then f i j else 1 := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp

/-- Evaluating the exact Weyl numerator yields the Vandermonde factor
used in the saddle integrand, with its sign fixed by the decreasing
staircase convention. -/
theorem eval₂_weylAlternant_eq_vandermonde {r : ℕ} {R : Type*} [CommRing R] (x : Fin r → R) :
    (stripAlternant (weightStaircase r)).eval₂ (Int.castRingHom R) x =
      ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (x i - x j) := by
  let M : Matrix (Fin r) (Fin r) R := Matrix.vandermonde (fun i ↦ x i.rev)
  rw [stripAlternant_eq_det]
  change MvPolynomial.eval₂Hom (Int.castRingHom R) x (Matrix.det _) = _
  rw [RingHom.map_det]
  have hM : (Matrix.of (fun k h => (MvPolynomial.X h : MvPolynomial (Fin r) ℤ) ^ weightStaircase r k)).map
      (MvPolynomial.eval₂Hom (Int.castRingHom R) x) =
      M.transpose.submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    simp [M, Matrix.vandermonde, Fin.val_rev, weightStaircase]
    congr 1
    omega
  change Matrix.det ((Matrix.of (fun k h => (MvPolynomial.X h : MvPolynomial (Fin r) ℤ) ^
    weightStaircase r k)).map (MvPolynomial.eval₂Hom (Int.castRingHom R) x)) = _
  rw [hM, Matrix.det_submatrix_equiv_self, Matrix.det_transpose, Matrix.det_vandermonde]
  rw [prod_Ioi_eq_prod_ite, prod_Ioi_eq_prod_ite]
  calc
    (∏ i : Fin r, ∏ j : Fin r, if i < j then x j.rev - x i.rev else 1) =
        ∏ i : Fin r, ∏ j : Fin r, if j < i then x j - x i else 1 := by
      rw [← Equiv.prod_comp (Fin.revPerm : Fin r ≃ Fin r)]
      apply Finset.prod_congr rfl
      intro i _
      rw [← Equiv.prod_comp (Fin.revPerm : Fin r ≃ Fin r)]
      apply Finset.prod_congr rfl
      intro j _
      simp
    _ = _ := Finset.prod_comm

end Foulkes.FixedScale
