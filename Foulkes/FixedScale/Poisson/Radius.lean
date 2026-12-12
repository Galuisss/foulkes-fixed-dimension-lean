import Foulkes.FixedScale.Poisson.Rows

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Real Filter Topology ColorMove
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d)

def baseSum :=
  ∑ α ∈ univ.filter (fun α : Atom r d => 1 ≤ α.val 0), exp (affineColorLog α z.u z.v)

theorem marked_sum (i : Fin (r+2)) :
    ∑ α : ↥(marked i d), exp (affineColorLog α.val z.u z.v) = exp (z.v i.succ)*z.baseSum := by
  rw [sum_coe_sort (marked i d) (fun α => exp (affineColorLog α z.u z.v)),baseSum,mul_sum]
  have h := i.succ_ne_zero
  refine sum_bij' (fun α hα => move i.succ 0 h 1 α (mem_filter.mp hα).2)
    (fun α hα => move 0 i.succ h.symm 1 α (mem_filter.mp hα).2) ?_ ?_ ?_ ?_ ?_
  · exact fun α hα => mem_filter.mpr ⟨mem_univ _,back h α (mem_filter.mp hα).2⟩
  · exact fun α hα => mem_filter.mpr ⟨mem_univ _,back h.symm α (mem_filter.mp hα).2⟩
  · exact fun α hα => reverse h α (mem_filter.mp hα).2
  · exact fun α hα => reverse h.symm α (mem_filter.mp hα).2
  · intro α hα
    rw [← exp_add,affineColorLog,affineColorLog,sum_move,z.eqs.1]
    push_cast;ring

theorem marked_weight (i : Fin (r+2)) :
    ∑ α : ↥(marked i d), z.occMean α.val * (α.val.val i.succ:ℝ) = weight x i.succ := by
  rw [sum_coe_sort (marked i d) (fun α => z.occMean α * (α.val i.succ:ℝ)),← z.occMean_weight]
  apply sum_subset (subset_univ _)
  intro α _ hα
  have he : α.val i.succ = 0 := by simp [marked] at hα;omega
  simp [he]

theorem bounded_radius (i : Fin (r+2)) :
    |weight x i.succ-exp (z.v i.succ)*z.baseSum| ≤ 2*exp (z.v i.succ)*weight x i.succ := by
  let S := ↥(marked i d)
  let f := fun α : S => z.occMean α.val * ((remove i α).val i.succ:ℝ)
  let g := fun α : S => z.occMean α.val * exp (affineColorLog α.val z.u z.v)
  have h₁ : ∑ α,f α ≤ exp (z.v i.succ)*weight x i.succ := by
    have he := z.remove_sum i (fun α => (α.val i.succ:ℝ)) (fun _ => Nat.cast_nonneg _)
    rwa [z.occMean_weight] at he
  have h₂ : ∑ α,g α ≤ exp (z.v i.succ)*weight x i.succ := by
    rw [← z.marked_weight,mul_sum]
    apply sum_le_sum
    intro α _
    have ht : (1:ℝ) ≤ α.val.val i.succ := by exact_mod_cast (mem_filter.mp α.property).2
    have hu := exp_le_exp.mpr (show affineColorLog α.val z.u z.v ≤ z.v i.succ by
      rw [z.remove_log];exact add_le_of_nonpos_left (z.eqs.2.1 _).le)
    unfold g
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (hu.trans (le_mul_of_one_le_right (exp_pos _).le ht)) (z.occMean_nonneg _)
  have he : weight x i.succ-exp (z.v i.succ)*z.baseSum = ∑ α, (f α+g α) := by
    rw [← z.marked_weight,← z.marked_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro α _
    unfold f g
    rw [remove_count,occMean,binaryDensity]
    have hh := sub_pos.mpr (exp_lt_one_iff.mpr (z.eqs.2.1 α.val))
    field_simp
    ring
  rw [he,sum_add_distrib,abs_of_nonneg]
  · linarith only [h₁,h₂]
  · exact add_nonneg
      (sum_nonneg fun α _ => mul_nonneg (z.occMean_nonneg _) (Nat.cast_nonneg _))
      (sum_nonneg fun α _ => mul_nonneg (z.occMean_nonneg _) (exp_pos _).le)

theorem lower_y (i : Fin (r+3)) :
    weight x i ≤ exp (z.v i)*(weight x i+n) := by
  by_cases hi : i=0
  · rw [hi,z.eqs.1,exp_zero,one_mul]; exact le_add_of_nonneg_right z.n_pos.le
  exact ColorMove.load_le z.eqs z.size z.d_pos i hi (z.v_nonpos _)

end
end Foulkes.FixedScale.LargeBox.Saddle
