import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Torsion
import Mathlib.Tactic.NoncommRing

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset

section

variable {J R : Type*} [Fintype J] [Ring R]

private theorem sum_mul_sum (F G : J → R) :
    (∑ i, F i) * (∑ j, G j) = ∑ i, ∑ j, F i * G j := by
  rw [sum_mul]
  simp only [mul_sum]

/-- Expanding the translation Laplacian using the creation-contraction relations. -/
theorem translation_laplacian_expansion [DecidableEq J] (C A L R₀ : J → R)
    (hLC : ∀ i j, Commute (L i) (C j)) (hRA : ∀ i j, Commute (R₀ i) (A j))
    (hCAR : ∀ i j, A j * C i + C i * A j = if i = j then 1 else 0) :
    (∑ j, A j * L j) * (∑ i, C i * R₀ i) + (∑ i, C i * R₀ i) * (∑ j, A j * L j) =
      (∑ i, L i * R₀ i) + ∑ i, ∑ j, (C i * A j) * (R₀ i * L j - L j * R₀ i) := by
  have hp (i j : J) :
      (A j * L j) * (C i * R₀ i) + (C i * R₀ i) * (A j * L j) =
        (if i = j then 1 else 0) * (L j * R₀ i) + (C i * A j) * (R₀ i * L j - L j * R₀ i) := by
    have h₁ : (A j * L j) * (C i * R₀ i) = (A j * C i) * (L j * R₀ i) := by
      calc
        _ = A j * ((L j * C i) * R₀ i) := by simp only [mul_assoc]
        _ = _ := by rw [(hLC j i).eq]; simp only [mul_assoc]
    have h₂ : (C i * R₀ i) * (A j * L j) = (C i * A j) * (R₀ i * L j) := by
      calc
        _ = C i * ((R₀ i * A j) * L j) := by simp only [mul_assoc]
        _ = _ := by rw [(hRA i j).eq]; simp only [mul_assoc]
    rw [h₁,h₂,← hCAR]
    noncomm_ring
  rw [sum_mul_sum, sum_mul_sum]
  rw [sum_comm (f := fun j i => (A j * L j) * (C i * R₀ i)), ← sum_add_distrib]
  simp only [← sum_add_distrib, hp]
  simp only [sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

/-- The square of a sum of pairwise anticommuting square-zero terms vanishes. -/
theorem sum_anticommuting_square_zero [IsAddTorsionFree R] (D : J → R)
    (hDiag : ∀ i, D i * D i = 0)
    (hOff : ∀ i j, i ≠ j → D i * D j = -(D j * D i)) :
    (∑ i, D i) * (∑ i, D i) = 0 := by
  let x := (∑ i, D i) * (∑ i, D i)
  have h : x = -x := by
    calc
      _ = ∑ i, ∑ j, D i * D j := sum_mul_sum D D
      _ = ∑ i, ∑ j, -(D j * D i) := by
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro j _
        by_cases h : i = j
        · subst j
          rw [hDiag, neg_zero]
        · exact hOff i j h
      _ = _ := by simp_rw [sum_neg_distrib]; rw [sum_comm, ← sum_mul_sum]
  have hz : 2 • x = 0 := calc
    _ = x + x := two_nsmul x
    _ = -x + x := congrArg (fun y => y + x) h
    _ = 0 := neg_add_cancel x
  exact two_nsmul_eq_zero.mp hz

end
end Foulkes.FixedScale.Parts
