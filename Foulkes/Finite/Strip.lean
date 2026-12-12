import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Nat.ModEq
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace Foulkes.Finite

open Finset MvPolynomial
open scoped Classical
noncomputable section

/-- A finite exponent tuple, viewed as the exponent of a multivariate monomial. -/
def stripExponent {n : ℕ} (v : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm v

@[simp] theorem stripExponent_apply {n : ℕ} (v : Fin n → ℕ) (h : Fin n) :
    stripExponent v h = v h := by
  simp [stripExponent]

@[simp] theorem stripExponent_inj {n : ℕ} {v w : Fin n → ℕ} :
    stripExponent v = stripExponent w ↔ v = w :=
  Finsupp.equivFunOnFinite.symm.injective.eq_iff

/-- The complete homogeneous polynomial `h_d(X₁^i,…,Xₙ^i)`. -/
def hAdams (n i d : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ α ∈ piAntidiag univ d, monomial (stripExponent (fun h => i * α h)) 1

/-- The alternant with exponent tuple `u`. For a partition, use `u = μ + δ`. -/
def stripAlternant {n : ℕ} (u : Fin n → ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ σ : Equiv.Perm (Fin n),
    monomial (stripExponent (fun h => u (σ h))) (Equiv.Perm.sign σ : ℤ)

/-- The monomial definition of the alternant is the usual determinant. -/
theorem stripAlternant_eq_det {n : ℕ} (u : Fin n → ℕ) :
    stripAlternant u = (Matrix.of fun k h => (X h : MvPolynomial (Fin n) ℤ) ^ u k).det := by
  classical
  rw [Matrix.det_apply]
  simp only [stripAlternant, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rw [MvPolynomial.prod_X_pow]
  have he : Finsupp.indicator univ (fun h _ => u (σ h)) =
      stripExponent (fun h => u (σ h)) := by
    ext h
    simp
  rw [he]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
    simp [Units.smul_def, hs]

/-- A row can be matched to a column precisely by a nonnegative number of stride steps. -/
def stripEntry (i l u : ℕ) : ℤ :=
  if u ≤ l ∧ l % i = u % i then 1 else 0

theorem stripEntry_eq_ite_exists (i l u : ℕ) :
    stripEntry i l u = if ∃ t : ℕ, l = u + i * t then 1 else 0 := by
  classical
  have heq : (u ≤ l ∧ l % i = u % i) ↔ ∃ t : ℕ, l = u + i * t := by
    constructor
    · rintro ⟨hle, hmod⟩
      obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp hmod.symm
      exact ⟨t, by omega⟩
    · rintro ⟨t, rfl⟩
      simp [Nat.add_mod]
  simp only [stripEntry, heq]

/-- The unoptimized single-step coefficient used by the strip enumeration. -/
def stripKernel {n : ℕ} (i : ℕ) (l u : Fin n → ℕ) : ℤ :=
  (Matrix.of fun k h => stripEntry i (l h) (u k)).det

/-- The kernel in the row/column convention of the coefficient formula. -/
theorem stripKernel_eq_indicator_det {n : ℕ} (i : ℕ) (l u : Fin n → ℕ) :
    stripKernel i l u = (Matrix.of fun h k => stripEntry i (l h) (u k)).det := by
  exact (Matrix.det_transpose (Matrix.of fun k h => stripEntry i (l h) (u k))).symm

private theorem strip_step_injective {n i : ℕ} (hi : 0 < i)
    (u : Fin n → ℕ) :
    Function.Injective (fun α : Fin n → ℕ => fun h => u h + i * α h) := by
  intro α β hab
  funext h
  apply Nat.mul_left_cancel hi
  exact Nat.add_left_cancel (congrFun hab h)

/-- A monomial in the product has one contribution for each admissible stride tuple.
Positivity of the stride makes that tuple unique. -/
theorem coeff_hAdams_mul_monomial {n i d : ℕ} (hi : 0 < i)
    (l u : Fin n → ℕ) (c : ℤ) :
    (hAdams n i d * monomial (stripExponent u) c).coeff (stripExponent l) =
      if ∃ α : Fin n → ℕ, (∑ h, α h) = d ∧
        l = (fun h => u h + i * α h) then c else 0 := by
  classical
  simp only [hAdams, Finset.sum_mul, coeff_sum, monomial_mul_monomial, one_mul, coeff_monomial]
  have heq (α : Fin n → ℕ) :
      stripExponent (fun h => i * α h) + stripExponent u = stripExponent l ↔
        l = (fun h => u h + i * α h) := by
    constructor
    · intro h
      funext k
      have hk := congrArg (fun v : Fin n →₀ ℕ => v k) h
      simpa [add_comm] using hk.symm
    · intro h
      ext k
      simpa [add_comm] using congrFun h k |>.symm
  simp only [heq]
  split_ifs with hex
  · obtain ⟨α, hα, hl⟩ := hex
    have hmem : α ∈ piAntidiag (univ : Finset (Fin n)) d := by simp [hα]
    rw [Finset.sum_eq_single α]
    · simp [hl]
    · intro β hβ hβα
      have hne : l ≠ (fun h => u h + i * β h) := by
        intro hβl
        apply hβα
        exact strip_step_injective hi u (hβl.symm.trans hl)
      simp [hne]
    · exact fun h => False.elim (h hmem)
  · apply Finset.sum_eq_zero
    intro α hα
    have hne : l ≠ (fun h => u h + i * α h) := by
      intro hl
      apply hex
      exact ⟨α, (mem_piAntidiag.mp hα).1, hl⟩
    simp [hne]

private theorem strip_exists_iff {n i d : ℕ} (hi : 0 < i)
    (l u : Fin n → ℕ)
    (hw : (∑ h, l h) = (∑ h, u h) + i * d) :
    (∃ α : Fin n → ℕ, (∑ h, α h) = d ∧
      l = (fun h => u h + i * α h)) ↔
      ∀ h, ∃ t : ℕ, l h = u h + i * t := by
  constructor
  · rintro ⟨α, _, hl⟩ h
    exact ⟨α h, congrFun hl h⟩
  · intro hs
    choose α hα using hs
    refine ⟨α, ?_, funext hα⟩
    apply Nat.mul_left_cancel hi
    have heq : (∑ h, l h) = (∑ h, u h) + i * ∑ h, α h := by
      simp_rw [hα]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    omega

/-- The signed single-step coefficient is the determinant of the stride indicator matrix.
The degree equation supplies the total number of removed steps. -/
theorem coeff_hAdams_mul_alternant {n i d : ℕ} (hi : 0 < i)
    (l u : Fin n → ℕ)
    (hw : (∑ h, l h) = (∑ h, u h) + i * d) :
    (hAdams n i d * stripAlternant u).coeff (stripExponent l) = stripKernel i l u := by
  classical
  rw [stripKernel, Matrix.det_apply']
  simp only [stripAlternant, Finset.mul_sum, coeff_sum, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rw [coeff_hAdams_mul_monomial hi]
  have hwσ : (∑ h, l h) = (∑ h, u (σ h)) + i * d := by
    simpa only [Equiv.sum_comp] using hw
  rw [strip_exists_iff hi l (fun h => u (σ h)) hwσ]
  simp only [stripEntry_eq_ite_exists, Finset.prod_boole, mem_univ, forall_const]
  split_ifs <;> simp

/-- The single-step formula extends linearly to every finite alternant expansion. -/
theorem coeff_hAdams_mul_alternant_sum {n i d : ℕ} (hi : 0 < i)
    {A : Type*} (s : Finset A) (l : Fin n → ℕ) (u : A → Fin n → ℕ) (c : A → ℤ)
    (hw : ∀ a ∈ s, (∑ h, l h) = (∑ h, u a h) + i * d) :
    (hAdams n i d * ∑ a ∈ s, C (c a) * stripAlternant (u a)).coeff (stripExponent l) =
      ∑ a ∈ s, c a * stripKernel i l (u a) := by
  classical
  simp only [Finset.mul_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [mul_left_comm, coeff_C_mul, coeff_hAdams_mul_alternant hi l (u a) (hw a ha)]

end
end Foulkes.Finite
