import Foulkes.FixedScale.Spatial.Mark

namespace Foulkes.FixedScale.Spatial.Saddle
open Finset Real Filter Topology
noncomputable section
variable {r d : ℕ} {w : Fin (r+2) → ℝ} {u M : ℝ} (z : Saddle d w u)

def rareBase := ∑ α ∈ inner (r+2) d, exp (logAt α u z.v)
def occupation (α : Atom (r+2) d) := binaryDensity (logAt α u z.v)

theorem occ_nonneg (α) (hα : α ∈ parts (r+2) d 2) : 0 ≤ z.occupation α :=
  (exp_pos _).le.trans (density_ge (logAt_neg z.count z.neg (nonsingleton _ _ α hα)))

theorem marked_sum (i : Fin (r+2)) :
    ∑ α : ↥(marked d i), exp (logAt α.val u z.v) = exp (z.v i)*z.rareBase := by
  rw [rareBase,← remove_sum i (fun β => exp (logAt β u z.v)),mul_sum]
  exact sum_congr rfl fun α _ => by rw [remove_log,exp_add,mul_comm]

theorem marked_weight (i : Fin (r+2)) :
    ∑ α : ↥(marked d i), z.occupation α.val * (part α.val i:ℝ) = w i := by
  rw [sum_coe_sort (marked d i) (fun α => z.occupation α * (part α i:ℝ)),← z.eqs i]
  unfold load
  simp_rw [mul_comm (part _ _:ℝ)]
  refine sum_subset (filter_subset _ _) ?_
  intro α hα hn
  have he : part α i = 0 := by
    by_contra hh
    exact hn (mem_filter.mpr ⟨hα,Nat.one_le_iff_ne_zero.mpr hh⟩)
  simp [he]

theorem inner_weight (i : Fin (r+2)) :
    ∑ β ∈ inner (r+2) d,exp (logAt β u z.v)*(part β i:ℝ) ≤
      2*exp (z.v i)*width z.v i*volume z.v := by
  refine le_trans ?_ (load_upper (inner (r+2) d) z.count z.neg i)
  apply sum_le_sum
  intro β hβ
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (density_ge (logAt_neg z.count z.neg
    (mem_filter.mp (mem_filter.mp hβ).1).2)) (Nat.cast_nonneg _)

theorem rare_repeat (i : Fin (r+2)) (hi : exp (z.v i) ≤ 1/2) :
    ∑ α : ↥(marked d i),z.occupation α.val*((part α.val i:ℝ)-1) ≤
      4*exp (z.v i)*width z.v i*amount z.v i := by
  simp_rw [← remove_count]
  refine (mark_weighted i z.count z.neg hi (fun β => (part β i:ℝ))
    (fun _ => Nat.cast_nonneg _)).trans ?_
  exact (mul_le_mul_of_nonneg_left (z.inner_weight i) (by positivity)).trans_eq
    (by unfold amount;ring)

theorem rare_mark (i : Fin (r+2)) :
    ∑ α : ↥(marked d i),z.occupation α.val * exp (logAt α.val u z.v) ≤ exp (z.v i)*w i := by
  rw [← z.marked_weight,mul_sum]
  apply sum_le_sum
  intro α _
  have ht : (1:ℝ) ≤ part α.val i := by exact_mod_cast (mem_filter.mp α.property).2
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((exp_marked i α z.count z.neg).trans (le_mul_of_one_le_right (exp_pos _).le ht))
    (z.occ_nonneg _ (mem_filter.mp α.property).1)

theorem rare_load (i : Fin (r+2)) (hi : exp (z.v i) ≤ 1/2) :
    |w i-exp (z.v i)*z.rareBase| ≤
      4*exp (z.v i)*width z.v i*amount z.v i + exp (z.v i)*w i := by
  have ht := add_le_add (z.rare_repeat i hi) (z.rare_mark i)
  rw [← sum_add_distrib] at ht
  refine le_trans ?_ ht
  rw [← z.marked_weight i,← z.marked_sum i,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ => ?_)
  have he : z.occupation α.val * (part α.val i:ℝ)-exp (logAt α.val u z.v) =
      z.occupation α.val*((part α.val i:ℝ)-1) +
        z.occupation α.val * exp (logAt α.val u z.v) := by
    have hh := sub_pos.mpr (exp_lt_one_iff.mpr (logAt_neg z.count z.neg
      (nonsingleton _ _ _ (mem_filter.mp α.property).1)))
    unfold occupation binaryDensity;field_simp;ring
  have hpos := z.occ_nonneg _ (mem_filter.mp α.property).1
  have hk : (1:ℝ) ≤ part α.val i := by exact_mod_cast (mem_filter.mp α.property).2
  rw [he,abs_of_nonneg (add_nonneg (mul_nonneg hpos (sub_nonneg.mpr hk))
    (mul_nonneg hpos (exp_pos _).le))]

end
end Foulkes.FixedScale.Spatial.Saddle
