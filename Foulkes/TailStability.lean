import Foulkes.TailStability.InnerDegree

namespace Foulkes.TailStability

open scoped BigOperators
open Finset MvPolynomial Foulkes.Finite OAI.Problem346.FiniteCharacter

private theorem staircase_le_first {r : ℕ} (i : Fin (r + 1)) :
    weightStaircase (r + 1) i ≤ weightStaircase (r + 1) 0 := by
  simp [weightStaircase]

/-- If the size outside the first row is at most both plethysm degrees, then
swapping the two symmetric powers preserves the actual Schur multiplicity. -/
theorem schurMultiplicity_smallTail_swap {r a b : ℕ} (lam : Fin (r + 1) → ℕ)
    (hsize : ∑ i, lam i = a * b) (hta : (∑ i : Fin r, lam i.succ) ≤ a)
    (htb : (∑ i : Fin r, lam i.succ) ≤ b) :
    schurMultiplicity a b lam = schurMultiplicity b a lam := by
  classical
  let δ := weightStaircase (r + 1)
  let v : Fin (r + 1) → ℕ := fun i => lam i + δ i
  change (plethysmWeight (r + 1) b a * stripAlternant δ).coeff (stripExponent v) =
    (plethysmWeight (r + 1) a b * stripAlternant δ).coeff (stripExponent v)
  simp only [stripAlternant, mul_sum, coeff_sum, coeff_mul_monomial']
  apply sum_congr rfl
  intro σ _
  let s : Fin (r + 1) → ℕ := fun i => δ (σ i)
  change (if stripExponent s ≤ stripExponent v then
      (plethysmWeight (r + 1) b a).coeff (stripExponent v - stripExponent s) *
        (Equiv.Perm.sign σ : ℤ) else 0) =
    (if stripExponent s ≤ stripExponent v then
      (plethysmWeight (r + 1) a b).coeff (stripExponent v - stripExponent s) *
        (Equiv.Perm.sign σ : ℤ) else 0)
  by_cases h : stripExponent s ≤ stripExponent v
  · simp only [h, ite_true]
    let w : Fin (r + 1) → ℕ := fun i => v i - s i
    have hsub : stripExponent v - stripExponent s = stripExponent w := by
      ext i
      simp [w]
    rw [hsub]
    congr 1
    have hsum (i : Fin (r + 1)) : w i + s i = lam i + δ i := by
      have hi : s i ≤ v i := by simpa using h i
      exact Nat.sub_add_cancel hi
    have hsperm : ∑ i, s i = ∑ i, δ i := Equiv.sum_comp σ δ
    have htotal : (∑ i, w i) + (∑ i, s i) = a * b + (∑ i, δ i) := by
      rw [← sum_add_distrib, sum_congr rfl (fun i _ => hsum i), sum_add_distrib, hsize]
    rw [hsperm] at htotal
    have hweight := Nat.add_right_cancel htotal
    have htail_staircase : (∑ i : Fin r, δ i.succ) ≤ ∑ i : Fin r, s i.succ := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsperm
      have hfirst : s 0 ≤ δ 0 := staircase_le_first (σ 0)
      omega
    have htail : (∑ i : Fin r, w i.succ) + (∑ i : Fin r, s i.succ) =
        (∑ i : Fin r, lam i.succ) + (∑ i : Fin r, δ i.succ) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl (fun i _ => hsum i.succ)
    have hw : (∑ i : Fin r, w i.succ) ≤ ∑ i : Fin r, lam i.succ := by omega
    exact plethysmWeight_smallTail_swap w (hweight.trans (Nat.mul_comm _ _))
      (hw.trans htb) (hw.trans hta)
  · simp [h]

end Foulkes.TailStability
