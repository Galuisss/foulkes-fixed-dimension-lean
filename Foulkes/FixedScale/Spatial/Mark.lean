import Foulkes.FixedScale.Spatial.Regime
import Foulkes.FixedScale.Poisson.Atom

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology ColorMove
noncomputable section
variable {k d : ℕ} {u : ℝ} {v : Fin k → ℝ}

def marked (d : ℕ) (i : Fin k) := (parts k d 2).filter fun α => 1 ≤ part α i
def inner (k d : ℕ) := (parts k d 1).filter (fun α => 1 ≤ α.val 0)

def remove (i : Fin k) (α : ↥(marked d i)) :=
  move i.succ 0 i.succ_ne_zero 1 α.val (mem_filter.mp α.property).2

def addMark (i : Fin k) (β : ↥(inner k d)) :=
  move 0 i.succ i.succ_ne_zero.symm 1 β.val (mem_filter.mp β.property).2

theorem remove_part (i : Fin k) (α : ↥(marked d i)) (j : Fin k) :
    part (remove i α) j + (if j=i then 1 else 0) = part α.val j := by
  have hh := (mem_filter.mp α.property).2
  by_cases hi : j=i
  · subst j
    unfold part at hh
    simp [remove,move,part,hh]
  simp [remove,move,part,hi]

theorem remove_mem (i : Fin k) (α : ↥(marked d i)) : remove i α ∈ inner k d := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,back _ _ _⟩
  have ht : ∑ j,part α.val j = ∑ j,part (remove i α) j + 1 := by
    simp_rw [← remove_part i α]
    simp [sum_add_distrib]
  have hh : 2 ≤ ∑ j,part α.val j := (mem_filter.mp (mem_filter.mp α.property).1).2
  omega

theorem addMark_mem (i : Fin k) (β : ↥(inner k d)) : addMark i β ∈ marked d i := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,back _ _ _⟩
  have ht (j : Fin k) : part (addMark i β) j = part β.val j + (if j=i then 1 else 0) := by
    simp [addMark,move,part]
  have hh : 1 ≤ ∑ j,part β.val j := (mem_filter.mp (mem_filter.mp β.property).1).2
  simp only [ht,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  omega

def removeEquiv (d : ℕ) (i : Fin k) : ↥(marked d i) ≃ ↥(inner k d) where
  toFun α := ⟨remove i α,remove_mem i α⟩
  invFun β := ⟨addMark i β,addMark_mem i β⟩
  left_inv α := Subtype.ext (reverse i.succ_ne_zero α.val (mem_filter.mp α.property).2)
  right_inv β := Subtype.ext (reverse i.succ_ne_zero.symm β.val (mem_filter.mp β.property).2)

theorem remove_log (i : Fin k) (α : ↥(marked d i)) (u : ℝ) (v : Fin k → ℝ) :
    logAt α.val u v = logAt (remove i α) u v + v i := by
  have he (j) : (part α.val j:ℝ)*v j =
      (part (remove i α) j:ℝ)*v j + if j=i then v i else 0 := by
    rw [← remove_part i α j,Nat.cast_add,add_mul]
    by_cases hj : j=i <;> simp [hj]
  simp only [logAt,he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,add_assoc]

theorem remove_count (i : Fin k) (α : ↥(marked d i)) :
    (part (remove i α) i:ℝ) = (part α.val i:ℝ)-1 := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast (by simpa only [ite_true] using remove_part i α i :
    part (remove i α) i+1 = part α.val i)

theorem remove_sum {E : Type*} [AddCommMonoid E] (i : Fin k) (F : Atom k d → E) :
    ∑ α : ↥(marked d i), F (remove i α) = ∑ β ∈ inner k d,F β := by
  rw [← sum_coe_sort (inner k d) F]
  exact Equiv.sum_comp (removeEquiv d i) (fun β => F β.val)

theorem exp_marked (i : Fin k) (α : ↥(marked d i)) (hu : u ≤ 0) (hv : ∀ i,v i < 0) :
    exp (logAt α.val u v) ≤ exp (v i) := by
  rw [remove_log]
  exact exp_le_exp.mpr (add_le_of_nonpos_left
    (logAt_neg hu hv (mem_filter.mp (mem_filter.mp (remove_mem i α)).1).2).le)

theorem mark_weighted (i : Fin k) (hu : u ≤ 0) (hv : ∀ i,v i < 0) (hi : exp (v i) ≤ 1/2)
    (F : Atom k d → ℝ) (hf : ∀ α,0 ≤ F α) :
    ∑ α : ↥(marked d i), binaryDensity (logAt α.val u v)*F (remove i α) ≤
      2*exp (v i)*∑ β ∈ inner k d, exp (logAt β u v)*F β := by
  rw [← remove_sum i (fun β => exp (logAt β u v)*F β),mul_sum]
  apply sum_le_sum
  intro α _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hf _)
  have hh := (exp_marked i α hu hv).trans hi
  have he : exp (logAt α.val u v) = exp (v i)*exp (logAt (remove i α) u v) := by
    rw [remove_log,exp_add,mul_comm]
  rw [binaryDensity,div_le_iff₀ (by linarith),mul_assoc 2,← he]
  linarith only [mul_le_mul_of_nonneg_right hh (exp_pos (logAt α.val u v)).le,exp_pos (logAt α.val u v)]

end
end Foulkes.FixedScale.Spatial
