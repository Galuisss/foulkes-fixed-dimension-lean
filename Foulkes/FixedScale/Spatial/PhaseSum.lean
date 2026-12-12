import Foulkes.FixedScale.Spatial.RareLimit
import Foulkes.FixedScale.Poisson.Jump

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Transition
noncomputable section
variable {k r d : ℕ} {w : Fin (r+2) → ℝ} {u : ℝ}

def blank (P : Finset (Fin k)) (φ : Fin k → ℝ) (i : Fin k) := if i ∈ P then 0 else φ i

theorem log_blank (P : Finset (Fin k)) (φ : Fin k → ℝ) (ψ : ℝ)
    (α : Atom k d) {j : Fin k} (hj : j ∉ P) :
    logAt α ψ (blank P φ) =
      logAt α ψ (blank (insert j P) φ) + part α j*φ j := by
  have he (i : Fin k) : (part α i:ℝ)*blank P φ i =
      (part α i:ℝ)*blank (insert j P) φ i + if j=i then (part α j:ℝ)*φ j else 0 := by
    by_cases hji : j=i
    · subst i; simp [blank,hj]
    simp [blank,hji,Ne.symm hji]
  simp only [logAt,he,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,add_assoc]

namespace Saddle
variable (z : Saddle d w u)

def phaseCost (ψ : ℝ) (φ : Fin (r+2) → ℝ) :=
  |ψ|+∑ i, 2*exp (z.v i)*(width z.v i*|φ i|)

theorem phaseCost_nonneg (ψ : ℝ) (φ : Fin (r+2) → ℝ) : 0 ≤ z.phaseCost ψ φ :=
  add_nonneg (abs_nonneg _) (sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (mul_nonneg (z.width_pos i).le (abs_nonneg _)))

theorem inner_phase (ψ : ℝ) (φ : Fin (r+2) → ℝ) :
    ∑ β ∈ inner (r+2) d, exp (logAt β u z.v)*|logAt β ψ φ| ≤ volume z.v*z.phaseCost ψ φ := by
  let p := fun β : Atom (r+2) d => exp (logAt β u z.v)
  have hh (β : Atom (r+2) d) : p β*|logAt β ψ φ| ≤
      p β*|ψ| + ∑ i,p β*(part β i:ℝ)*|φ i| := by
    have he : |logAt β ψ φ| ≤ |ψ|+∑ i, (part β i:ℝ)*|φ i| :=
      (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans_eq
        (sum_congr rfl fun i _ => by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)])))
    refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans_eq ?_
    simp only [p,mul_add,mul_sum,mul_assoc]
  have ht := sum_le_sum (s:=inner (r+2) d) fun β _ => hh β
  rw [sum_add_distrib,← sum_mul,sum_comm (s:=inner _ _) (t:=univ)
    (f:=fun β i => p β*(part β i:ℝ)*|φ i|)] at ht
  rw [phaseCost,mul_add,mul_sum (a:=volume z.v)]
  refine ht.trans (add_le_add (mul_le_mul_of_nonneg_right
    (exp_sum_le _ z.count z.neg) (abs_nonneg _)) (sum_le_sum fun i _ => ?_))
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (z.inner_weight i) (abs_nonneg _)).trans_eq (by ring)

def jumpBudget (i : Fin (r+2)) (ψ : ℝ) (φ : Fin (r+2) → ℝ) :=
  4*(exp (z.v i)*w i) + 8*(amount z.v i*z.phaseCost ψ φ) +
    24*(exp (z.v i)*width z.v i*amount z.v i)

theorem jump_budget (i : Fin (r+2)) (hi : exp (z.v i) ≤ 1/2)
    (ψ : ℝ) (φ : Fin (r+2) → ℝ) (hf : φ i = 0) :
    ∑ α : ↥(marked d i), (4*exp (logAt α.val u z.v)+4*|logAt α.val ψ φ|+
      6*((part α.val i:ℝ)-1))*z.occupation α.val ≤ z.jumpBudget i ψ φ := by
  have he (α : ↥(marked d i)) : logAt α.val ψ φ = logAt (remove i α) ψ φ := by
    rw [remove_log, hf, add_zero]
  have ht := (mark_weighted i z.count z.neg hi (fun β : Atom (r+2) d => |logAt β ψ φ|)
    (fun _ => abs_nonneg _)).trans (mul_le_mul_of_nonneg_left (z.inner_phase ψ φ) (by positivity))
  change ∑ α : ↥(marked d i), z.occupation α.val * |logAt (remove i α) ψ φ| ≤ _ at ht
  simp only [he,add_mul,sum_add_distrib,
    mul_assoc,← mul_sum,jumpBudget,amount]
  simp only [mul_comm _ (z.occupation _)]
  have ht' := z.rare_repeat i hi
  unfold amount at ht'
  linarith only [ht,z.rare_mark i,ht']

theorem jump_insert (P : Finset (Fin (r+2))) (φ : Fin (r+2) → ℝ) (ψ : ℝ)
    (i : Fin (r+2)) (hi : i ∉ P) (ht : exp (z.v i) ≤ 1/2) :
    ‖Box.centeredLog (parts (r+2) d 2) u (pad z.v) ψ (pad (blank P φ)) -
      Box.centeredLog (parts (r+2) d 2) u (pad z.v) ψ (pad (blank (insert i P) φ)) -
      w i * LargeBox.jump (φ i)‖ ≤ z.jumpBudget i ψ (blank (insert i P) φ) := by
  let χ := blank (insert i P) φ
  let E := fun α : Atom (r+2) d =>
    LargeBox.AtomLog.linear (exp (logAt α u z.v)) (logAt α ψ (blank P φ)) 1 -
    LargeBox.AtomLog.linear (exp (logAt α u z.v)) (logAt α ψ χ) 1 -
    (part α i:ℂ)*(z.occupation α:ℂ)*LargeBox.jump (φ i)
  have he : ∑ α ∈ parts (r+2) d 2,E α = ∑ α : ↥(marked d i),E α.val := by
    rw [sum_coe_sort (marked d i) E]
    symm
    apply sum_subset (filter_subset _ _)
    intro α hα hn
    have hz : part α i = 0 := by
      by_contra hh
      exact hn (mem_filter.mpr ⟨hα,Nat.one_le_iff_ne_zero.mpr hh⟩)
    simp only [E,log_blank P φ ψ α hi,hz,Nat.cast_zero,zero_mul,add_zero,sub_self,χ]
  have hj : χ i = 0 := by simp [χ,blank]
  rw [← z.eqs i,load,Complex.ofReal_sum,sum_mul]
  simp only [Box.centeredLog,Box.atomRadius,pad_logAt,← sum_sub_distrib,
    Complex.ofReal_mul,Complex.ofReal_natCast]
  change ‖∑ α ∈ parts (r+2) d 2,E α‖ ≤ _
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans ?_ (z.jump_budget i ht ψ χ hj))
  apply sum_le_sum
  intro α _
  unfold E
  rw [log_blank P φ ψ α.val hi]
  exact LargeBox.AtomLog.linear_jump (logAt_neg z.count z.neg
    (nonsingleton _ _ _ (mem_filter.mp α.property).1)) _ _ _ (mem_filter.mp α.property).2

end Saddle
end
end Foulkes.FixedScale.Spatial
