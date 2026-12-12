import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Finset.Powerset

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical InnerProductSpace
open Finset

noncomputable section

abbrev ExteriorLabel (t q : ℕ) := {s : Finset (Fin t) // s.card = q}

/-- The sign of inserting a letter into the increasing exterior basis. -/
def exteriorInsertionSign {t : ℕ} (s : Finset (Fin t)) (i : Fin t) : ℝ :=
  (-1 : ℝ) ^ (s.filter (· < i)).card

/-- The matrix coefficient of exterior multiplication by i after contraction by j. -/
def exteriorExchange {t q : ℕ} (i j : Fin t) (s u : ExteriorLabel t q) : ℝ :=
  if j ∈ s.val ∧ i ∈ u.val ∧ s.val.erase j = u.val.erase i then
    exteriorInsertionSign (s.val.erase j) i * exteriorInsertionSign (s.val.erase j) j else 0

theorem exteriorExchange_symm {t q : ℕ} (i j : Fin t) (s u : ExteriorLabel t q) :
    exteriorExchange i j s u = exteriorExchange j i u s := by
  by_cases h : j ∈ s.val ∧ i ∈ u.val ∧ s.val.erase j = u.val.erase i
  · rw [exteriorExchange, ite_eq_left h, exteriorExchange, ite_eq_left ⟨h.2.1,h.1,h.2.2.symm⟩, h.2.2,
      mul_comm]
  · rw [exteriorExchange, ite_eq_right h, exteriorExchange,
      ite_eq_right (fun h' => h ⟨h'.2.1,h'.1,h'.2.2.symm⟩)]

theorem exteriorExchange_diag {t q : ℕ} (i : Fin t) (s u : ExteriorLabel t q) :
    exteriorExchange i i s u = if u = s ∧ i ∈ s.val then 1 else 0 := by
  by_cases h : i ∈ s.val ∧ i ∈ u.val ∧ s.val.erase i = u.val.erase i
  · have he : u = s := Subtype.ext <| by
      rw [← insert_erase h.2.1, ← insert_erase h.1, h.2.2]
    rw [exteriorExchange, ite_eq_left h, ite_eq_left ⟨he,h.1⟩, exteriorInsertionSign, ← mul_pow]
    simp
  · rw [exteriorExchange, ite_eq_right h, ite_eq_right]
    rintro ⟨rfl,hi⟩
    exact h ⟨hi,hi,rfl⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {t q : ℕ}

private def couplingEntry (E : Fin t → Fin t → V →ₗ[ℂ] V) (z : ExteriorLabel t q → V)
    (i j : Fin t) (s u : ExteriorLabel t q) : ℝ :=
  exteriorExchange i j s u * (⟪E j i (z s), z u⟫_ℂ).re

private theorem inner_self_re (v : V) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) v

/-- The quadratic form of the color action coupled to the exterior action. -/
def exteriorCouplingEnergy (E : Fin t → Fin t → V →ₗ[ℂ] V) (z : ExteriorLabel t q → V) : ℝ :=
  ∑ i, ∑ j, ∑ s, ∑ u, couplingEntry E z i j s u

private theorem couplingEntry_symm [FiniteDimensional ℂ V]
    (E : Fin t → Fin t → V →ₗ[ℂ] V) (z : ExteriorLabel t q → V)
    (hAdj : ∀ i j, (E i j).adjoint = E j i) (i j : Fin t) (s u : ExteriorLabel t q) :
    couplingEntry E z i j s u = couplingEntry E z j i u s := by
  have h : ⟪E j i (z s), z u⟫_ℂ = star ⟪E i j (z u), z s⟫_ℂ := by
    rw [← hAdj i j, LinearMap.adjoint_inner_left]
    exact (inner_conj_symm (𝕜 := ℂ) (z s) (E i j (z u))).symm
  rw [couplingEntry, couplingEntry, exteriorExchange_symm i j s u, h]
  rfl

private theorem couplingEntry_nonpos_of_lt (E : Fin t → Fin t → V →ₗ[ℂ] V) (z : ExteriorLabel t q → V)
    (i j : Fin t) (s u : ExteriorLabel t q)
    (h : exteriorExchange i j s u ≠ 0 → E j i (z s) = -(exteriorExchange i j s u : ℂ) • z u) :
    couplingEntry E z i j s u ≤ 0 := by
  unfold couplingEntry
  by_cases he : exteriorExchange i j s u = 0
  · rw [he, zero_mul]
  · rw [h he, neg_smul, inner_neg_left, Complex.neg_re, inner_smul_left]
    simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, inner_self_re]
    rw [mul_neg, ← mul_assoc, neg_nonpos]
    exact mul_nonneg (mul_self_nonneg _) (sq_nonneg _)

/-- On highest vectors the off-diagonal color-exterior couplings are nonpositive.
The diagonal is bounded by q times the largest color weight minus one. -/
theorem exteriorCouplingEnergy_le [FiniteDimensional ℂ V] (E : Fin t → Fin t → V →ₗ[ℂ] V)
    (z : ExteriorLabel t q → V) (μ : Fin t → ℕ) (m : ℕ)
    (hAdj : ∀ i j, (E i j).adjoint = E j i) (hm : ∀ i, μ i ≤ m)
    (hDiag : ∀ i s, i ∈ s.val → E i i (z s) = ((μ i : ℂ) - 1) • z s)
    (hHigh : ∀ i j, j < i → ∀ s u, exteriorExchange i j s u ≠ 0 →
      E j i (z s) = -(exteriorExchange i j s u : ℂ) • z u) :
    exteriorCouplingEnergy E z ≤ (q : ℝ) * ((m : ℝ) - 1) * ∑ s, ‖z s‖ ^ 2 := by
  have hOff (i j : Fin t) (hij : j ≠ i) (s u : ExteriorLabel t q) : couplingEntry E z i j s u ≤ 0 := by
    rcases lt_or_gt_of_ne hij with hj | hj
    · exact couplingEntry_nonpos_of_lt E z i j s u (hHigh i j hj s u)
    · rw [couplingEntry_symm E z hAdj]
      exact couplingEntry_nonpos_of_lt E z j i u s (hHigh j i hj u s)
  have hTerms (i : Fin t) :
      (∑ j, ∑ s, ∑ u, couplingEntry E z i j s u) ≤ ∑ s, ∑ u, couplingEntry E z i i s u := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    exact add_le_of_nonpos_left (sum_nonpos (fun j hj =>
      sum_nonpos (fun s _ => sum_nonpos (fun u _ => hOff i j (mem_erase.1 hj).1 s u))))
  have hBound (s : ExteriorLabel t q) :
      (∑ i, ∑ u, couplingEntry E z i i s u) ≤ (q : ℝ) * ((m : ℝ) - 1) * ‖z s‖ ^ 2 := by
    have hCoeff (i : Fin t) :
        (∑ u, couplingEntry E z i i s u) = if i ∈ s.val then ((μ i : ℝ) - 1) * ‖z s‖ ^ 2 else 0 := by
      rw [sum_eq_single s]
      · by_cases hi : i ∈ s.val
        · rw [ite_eq_left hi, couplingEntry, exteriorExchange_diag, ite_eq_left ⟨rfl,hi⟩, one_mul, hDiag i s hi,
            inner_smul_left]
          rw [map_sub, map_natCast, map_one, Complex.mul_re, inner_self_re]
          simp
        · rw [ite_eq_right hi, couplingEntry, exteriorExchange_diag, ite_eq_right (fun h => hi h.2), zero_mul]
      · intro u _ hu
        rw [couplingEntry, exteriorExchange_diag, ite_eq_right (fun h => hu h.1), zero_mul]
      · simp
    simp_rw [hCoeff]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    calc
      _ ≤ ∑ _i ∈ s.val, ((m : ℝ) - 1) * ‖z s‖ ^ 2 := by
        apply sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hm i) _) (sq_nonneg _)
      _ = _ := by rw [sum_const, s.property, nsmul_eq_mul, mul_assoc]
  calc
    _ ≤ ∑ i, ∑ s, ∑ u, couplingEntry E z i i s u := sum_le_sum (fun i _ => hTerms i)
    _ = ∑ s, ∑ i, ∑ u, couplingEntry E z i i s u := sum_comm
    _ ≤ _ := by rw [mul_sum]; exact sum_le_sum (fun s _ => hBound s)

end
end Foulkes.FixedScale.Parts
