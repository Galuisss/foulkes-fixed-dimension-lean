import Foulkes.FixedScale.LargeBox.Separated

namespace Foulkes.FixedScale
open Finset Foulkes.Finite Real
noncomputable section

namespace ColorMove
variable {k d : ℕ} {i j : Fin k}

theorem back (h : i ≠ j) (α : InnerWeights k d) (hα : 1 ≤ α.val i) :
    1 ≤ (move i j h 1 α hα).val j := by simp [move]

theorem reverse (h : i ≠ j) (α : InnerWeights k d) (hα : 1 ≤ α.val i) :
    move j i h.symm 1 _ (back h α hα) = α := by
  apply Subtype.ext
  funext u
  by_cases hu : u=i
  · subst u; simp [move,hα]
  by_cases hv : u=j
  · subst u; simp [move,h.symm]
  simp [move,hu]

def occ (i j : Fin k) (α : InnerWeights k d) : ℝ :=
  α.val i * ((α.val j:ℝ)+1)

theorem occ_nonneg (α : InnerWeights k d) : 0 ≤ occ i j α := by unfold occ; positivity

theorem sum_occ (F : InnerWeights k d → ℝ) :
    ∑ α : InnerWeights k d, occ i j α * F α =
      ∑ α ∈ univ.filter (fun α : InnerWeights k d => 1 ≤ α.val i), occ i j α * F α := by
  symm
  apply sum_subset (subset_univ _)
  intro α _ hα
  have h₀ : α.val i = 0 := by simp at hα; omega
  simp [occ,h₀]

theorem transport (h : i ≠ j) {F G : InnerWeights k d → ℝ}
    (he : ∀ α (hα : 1 ≤ α.val i), G (move i j h 1 α hα) = F α) :
    ∑ α : InnerWeights k d, occ i j α * F α =
    ∑ α : InnerWeights k d, occ j i α * G α := by
  rw [sum_occ,sum_occ (i:=j)]
  refine sum_bij' (fun α hα => move i j h 1 α (mem_filter.mp hα).2)
    (fun α hα => move j i h.symm 1 α (mem_filter.mp hα).2) ?_ ?_ ?_ ?_ ?_
  · exact fun α hα => mem_filter.mpr ⟨mem_univ _,back h α (mem_filter.mp hα).2⟩
  · exact fun α hα => mem_filter.mpr ⟨mem_univ _,back h.symm α (mem_filter.mp hα).2⟩
  · exact fun α hα => reverse h α (mem_filter.mp hα).2
  · exact fun α hα => reverse h.symm α (mem_filter.mp hα).2
  intro α hα
  have ha := (mem_filter.mp hα).2
  rw [he]
  simp [occ,move,h,h.symm,Nat.cast_sub ha,mul_comm]

end ColorMove

namespace LargeBox.Saddle
open ColorMove
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {i j : Fin (r+3)}

def quotientRadius (i j : Fin (r+3)) := exp (z.v j-z.v i)

theorem quotient_le (hij : i < j) : z.quotientRadius i j ≤ 1 :=
  exp_le_one_iff.mpr (sub_nonpos.mpr (z.data.2.1 hij.le))

def edgeTerm (i j : Fin (r+3)) (α : Atom r d) :=
  occ i j α * (binaryDensity (affineColorLog α z.u z.v) /
    (1-exp (affineColorLog α z.u z.v)*z.quotientRadius i j))

def edgeSum (i j : Fin (r+3)) := ∑ α : Atom r d, z.edgeTerm i j α

theorem edge_denom (hij : i < j) (α : Atom r d) :
    0 < 1-exp (affineColorLog α z.u z.v)*z.quotientRadius i j :=
  sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right (exp_pos _).le (z.quotient_le hij))
    (exp_lt_one_iff.mpr (z.eqs.2.1 α)))

/-- Transfer one unit from i to j. The difference of the two resulting
geometric densities factors exactly by the Weyl root. -/
theorem edge_identity (hij : i < j) :
    weight x i - weight x j = (1-z.quotientRadius i j)*z.edgeSum i j := by
  let f (α : Atom r d) := binaryDensity (affineColorLog α z.u z.v)
  let g (α : Atom r d) := binaryDensity (affineColorLog α z.u z.v+(z.v j-z.v i))
  have he : ∑ α, occ i j α*g α = ∑ α, occ j i α*f α := by
    apply transport hij.ne
    intro α hα
    simp only [f,g,affineColorLog,sum_move,Nat.cast_one,one_mul,add_assoc]
  have h₁ : weight x i-weight x j = (∑ α, occ i j α*f α) - ∑ α, occ j i α*f α := by
    rw [← z.eqs.2.2 i,← z.eqs.2.2 j,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro α _
    unfold occ f; ring
  rw [h₁,← he,← sum_sub_distrib,edgeSum,mul_sum]
  apply sum_congr rfl
  intro α _
  have hd := z.edge_denom hij α
  have ht := sub_pos.mpr (exp_lt_one_iff.mpr (z.eqs.2.1 α))
  unfold f g edgeTerm binaryDensity
  rw [exp_add]
  unfold quotientRadius at *
  field_simp
  ring

end LargeBox.Saddle
end
end Foulkes.FixedScale
