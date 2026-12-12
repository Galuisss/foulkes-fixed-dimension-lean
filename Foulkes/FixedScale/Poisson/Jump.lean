import Foulkes.FixedScale.Poisson.Removal

namespace Foulkes.FixedScale.LargeBox
open Finset Real Foulkes.Finite Saddle
noncomputable section
variable {r n d : ℕ} {x : Configuration r}

def blank (B : Finset (Fin (r+3))) (v : Phases r) (i : Fin (r+3)) :=
  if i ∈ B then 0 else v i

theorem affine_blank (B : Finset (Fin (r+3))) (φ : Phases r) (ψ : ℝ)
    (α : Atom r d) {j : Fin (r+3)} (hj : j ∉ B) :
    affineColorLog α ψ (blank B φ) =
      affineColorLog α ψ (blank (insert j B) φ) + α.val j*φ j := by
  have he (i : Fin (r+3)) : (α.val i:ℝ)*blank B φ i =
      (α.val i:ℝ)*blank (insert j B) φ i + if j=i then (α.val j:ℝ)*φ j else 0 := by
    by_cases hji : j=i
    · subst i; simp [blank,hj]
    simp [blank,hji,Ne.symm hji]
  simp only [affineColorLog,he,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,add_assoc]

namespace Saddle
variable (z : Saddle x n d)

theorem jump_insert (B : Finset (Fin (r+3))) (φ : Phases r) (ψ : ℝ)
    (h₀ : φ 0 = 0) (i : Fin (r+2)) (hi : i.succ ∉ B) :
    ‖z.centeredLog ψ (blank B φ) - z.centeredLog ψ (blank (insert i.succ B) φ) -
      weight x i.succ * jump (φ i.succ)‖ ≤
        z.poissonBudget i ψ (blank (insert i.succ B) φ) := by
  let χ := blank (insert i.succ B) φ
  let E (α : Atom r d) :=
    AtomLog.linear (exp (affineColorLog α z.u z.v)) (affineColorLog α ψ (blank B φ)) 1 -
    AtomLog.linear (exp (affineColorLog α z.u z.v)) (affineColorLog α ψ χ) 1 -
    (α.val i.succ:ℂ)*(z.occMean α:ℂ)*jump (φ i.succ)
  have he :
      z.centeredLog ψ (blank B φ) - z.centeredLog ψ χ -
        weight x i.succ * jump (φ i.succ) = ∑ α, E α := by
    rw [← z.eqs.2.2 i.succ,Complex.ofReal_sum,sum_mul,centeredLog,centeredLog,← sum_sub_distrib,
      ← sum_sub_distrib]
    exact sum_congr rfl fun α _ => by simp only [Complex.ofReal_mul,Complex.ofReal_natCast,E,occMean]
  have ht : ∑ α,E α = ∑ α : ↥(marked i d), E α.val := by
    rw [sum_coe_sort (marked i d) E]
    symm
    apply sum_subset (subset_univ _)
    intro α _ hα
    have hz : α.val i.succ = 0 := by simp [marked] at hα; omega
    simp only [E,affine_blank B φ ψ α hi,hz,Nat.cast_zero,zero_mul,add_zero,sub_self,χ]
  have hχ : χ 0 = 0 := by simp [χ,blank,h₀]
  have hj : χ i.succ = 0 := by simp [χ,blank]
  rw [he,ht]
  refine (norm_sum_le _ _).trans (le_trans ?_ (z.budget i ψ χ hχ hj))
  apply sum_le_sum
  intro α _
  unfold E
  rw [affine_blank B φ ψ α.val hi]
  exact AtomLog.linear_jump (z.eqs.2.1 _) _ _ _ (mem_filter.mp α.property).2

end Saddle
end
end Foulkes.FixedScale.LargeBox
