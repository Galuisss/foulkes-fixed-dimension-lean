import Foulkes.Transition.CurveCentralTaylor

namespace Foulkes.FixedScale.Transition

open Finset
open scoped BigOperators
noncomputable section

/-- Removing a finite count window costs the absolute sum of its
omitted centered moments. -/
theorem norm_partialCenteredMoment_sub_tsum_le (S : Finset ℕ) (s : ℝ) (a : ℕ → ℂ)
    (n : ℕ) (ha : Summable fun j : ℕ => ‖((j:ℂ)-s)^n*a j‖) :
    ‖(∑ j ∈ S, ((j:ℂ)-s)^n*a j)-(∑' j : ℕ, ((j:ℂ)-s)^n*a j)‖ ≤
      ∑' j : {j // j ∉ S}, ‖((j.val:ℂ)-s)^n*a j.val‖ := by
  rw [← ha.of_norm.sum_add_tsum_compl (s:=S),sub_add_cancel_left,norm_neg]
  exact norm_tsum_le_tsum_norm (ha.subtype _)

/-- After Taylor expansion of the axis factor, the sole leading term
is the zeroth full-count moment. All higher terms have explicit
moment errors and absolute tails. -/
theorem norm_sum_countTaylor_sub_le (S : Finset ℕ) (s : ℝ)
    (a : ℕ → ℂ) (F : ℂ → ℂ) (k : ℕ)
    (ha : ∀ n ≤ k, Summable fun j : ℕ => ‖((j:ℂ)-s)^n*a j‖) :
    let A := fun n => ((n.factorial:ℂ)⁻¹*iteratedDeriv n F 0)
    let M := fun n : ℕ => ∑' j : ℕ, ((j:ℂ)-s)^n*a j
    let E := fun n : ℕ => ∑' j : {j // j ∉ S}, ‖((j.val:ℂ)-s)^n*a j.val‖
    ‖(∑ j ∈ S, countTaylor F k ((j:ℂ)-s)*a j) - F 0*(∑' j, a j)‖ ≤
      ‖F 0‖*E 0 + ∑ n ∈ range k, ‖A (n+1)‖*(‖M (n+1)‖ + E (n+1)) := by
  dsimp only
  let A (n : ℕ) := ((n.factorial:ℂ)⁻¹*iteratedDeriv n F 0)
  let P (n : ℕ) := ∑ j ∈ S, ((j:ℂ)-s)^n*a j
  let M (n : ℕ) := ∑' j : ℕ, ((j:ℂ)-s)^n*a j
  let E (n : ℕ) := ∑' j : {j // j ∉ S}, ‖((j.val:ℂ)-s)^n*a j.val‖
  have h (n : ℕ) (hn : n ≤ k) : ‖P n-M n‖ ≤ E n :=
    norm_partialCenteredMoment_sub_tsum_le S s a n (ha n hn)
  have hSum : (∑ j ∈ S, countTaylor F k ((j:ℂ)-s)*a j) = ∑ n ∈ range (k+1), A n*P n := by
    unfold countTaylor P A
    simp only [sum_mul,mul_sum,mul_assoc]
    exact sum_comm
  have hA : A 0 = F 0 := by simp [A]
  have hM : M 0 = ∑' j, a j := by simp [M]
  rw [hSum,sum_range_succ',hA,← hM]
  rw [show ((∑ n ∈ range k, A (n+1)*P (n+1))+F 0*P 0)-F 0*M 0 =
    F 0*(P 0-M 0)+∑ n ∈ range k, A (n+1)*P (n+1) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h 0 (Nat.zero_le k)) (norm_nonneg _)
  · apply sum_le_sum
    intro n hn
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hp := h (n+1) (Nat.succ_le_of_lt (mem_range.mp hn))
    have htri := norm_add_le (P (n+1)-M (n+1)) (M (n+1))
    rw [sub_add_cancel] at htri
    exact htri.trans ((add_le_add hp (le_rfl : ‖M (n+1)‖ ≤ ‖M (n+1)‖)).trans_eq (add_comm _ _))

end
end Foulkes.FixedScale.Transition
