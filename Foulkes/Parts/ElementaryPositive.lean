import Foulkes.Parts.SchurPositive
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

noncomputable section

variable {t : ℕ}

/-- The coefficient at a strict exponent is the sum over its indicator shifts. -/
theorem coeff_esymm_mul_alternant_eq_indicatorSum (k : ℕ) (u w : Fin t → ℕ)
    (hu : StrictAnti u) (hw : StrictAnti w) :
    (esymm (Fin t) ℤ k * stripAlternant u).coeff (stripExponent w) =
      ∑ S ∈ powersetCard k (univ : Finset (Fin t)),
        if (∀ i, w i = u i + if i ∈ S then 1 else 0) then 1 else 0 := by
  rw [esymm_eq_sum_monomial, stripAlternant, sum_mul, coeff_sum]
  apply sum_congr rfl
  intro S _
  have hS (i : Fin t) : (∑ c ∈ S, Finsupp.single c (1 : ℕ) i) = if i ∈ S then 1 else 0 := by
    simp [Finsupp.single_apply, eq_comm]
  have hcomp (σ : Equiv.Perm (Fin t)) :
      ((∑ c ∈ S, Finsupp.single c 1) + stripExponent (fun i => u (σ i)) = stripExponent w) ↔
        ∀ i, w i = u (σ i) + if i ∈ S then 1 else 0 := by
    rw [DFunLike.ext_iff]
    simp only [Finsupp.add_apply, stripExponent_apply, Finsupp.finsetSum_apply, hS]
    exact forall_congr' fun i => by rw [add_comm, eq_comm]
  rw [mul_sum, coeff_sum, sum_eq_single (1 : Equiv.Perm (Fin t))]
  · simp only [Equiv.Perm.one_apply, monomial_mul_monomial, one_mul, map_one, Units.val_one]
    have h := hcomp (1 : Equiv.Perm (Fin t))
    simp only [Equiv.Perm.one_apply] at h
    simp only [coeff_monomial, h]
  · intro σ _ hσ
    rw [monomial_mul_monomial, one_mul, coeff_monomial]
    apply ite_eq_right
    intro e
    have he := (hcomp σ).1 e
    have hs : StrictMono σ := by
      intro i j hij
      by_contra! h
      have hlt : σ j < σ i := lt_of_le_of_ne h (fun e => hij.ne (σ.injective e.symm))
      have hu' := hu hlt
      have hw' := hw hij
      have h₁ := he i
      have h₂ := he j
      split_ifs at h₁ h₂ <;> omega
    exact hσ (Equiv.ext (fun i => congrFun hs.eq_id i))
  · simp

/-- Multiplication by an elementary symmetric polynomial has nonnegative
coefficients against a strictly decreasing alternant. -/
theorem coeff_esymm_mul_alternant_nonneg (k : ℕ) (u w : Fin t → ℕ)
    (hu : StrictAnti u) (hw : StrictAnti w) :
    0 ≤ (esymm (Fin t) ℤ k * stripAlternant u).coeff (stripExponent w) := by
  rw [coeff_esymm_mul_alternant_eq_indicatorSum k u w hu hw]
  exact sum_nonneg fun S _ => by split <;> decide

theorem schurPositive_esymm (t k : ℕ) : SchurPositive (esymm (Fin t) ℤ k) := by
  intro w hw
  exact coeff_esymm_mul_alternant_nonneg k _ _ (weightStaircase_strictAnti t)
    (youngShifted_strictAnti w hw)

end
end Foulkes.FixedScale.Parts
