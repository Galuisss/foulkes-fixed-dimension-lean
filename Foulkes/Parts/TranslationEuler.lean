import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

namespace Foulkes.FixedScale.Parts

open scoped BigOperators
open Finset

variable {X : ℕ → Type*} [∀ q, AddCommGroup (X q)] [∀ q, Module ℂ (X q)]
variable [∀ q, FiniteDimensional ℂ (X q)]

/-- Alternating the dimensions of an exact positive-degree complex leaves the
zeroth kernel and the signed outgoing rank at the endpoint. -/
theorem alternating_finrank_eq_ker_add_range (d : ∀ q, X q →ₗ[ℂ] X (q + 1))
    (hExact : ∀ q, (d q).range = (d (q + 1)).ker) (n : ℕ) :
    (∑ q ∈ range (n + 1), (-1 : ℤ) ^ q * (Module.finrank ℂ (X q) : ℤ)) =
      Module.finrank ℂ (d 0).ker + (-1 : ℤ) ^ n * (Module.finrank ℂ (d n).range : ℤ) := by
  have hr (q : ℕ) :
      (Module.finrank ℂ (X q) : ℤ) = Module.finrank ℂ (d q).ker + Module.finrank ℂ (d q).range := by
    exact_mod_cast ((d q).finrank_range_add_finrank_ker.trans (Eq.refl _)).symm.trans (add_comm _ _)
  induction n with
  | zero => simp only [zero_add, sum_range_one, pow_zero, one_mul]; exact hr 0
  | succ n ih =>
    rw [sum_range_succ, ih, hr (n + 1), ← hExact n, pow_succ]
    ring

theorem alternating_finrank_eq_ker (d : ∀ q, X q →ₗ[ℂ] X (q + 1))
    (hExact : ∀ q, (d q).range = (d (q + 1)).ker) (n : ℕ) (hLast : d n = 0) :
    (∑ q ∈ range (n + 1), (-1 : ℤ) ^ q * (Module.finrank ℂ (X q) : ℤ)) =
      Module.finrank ℂ (d 0).ker := by
  rw [alternating_finrank_eq_ker_add_range d hExact n, hLast, LinearMap.range_zero, finrank_bot]
  simp

end Foulkes.FixedScale.Parts
