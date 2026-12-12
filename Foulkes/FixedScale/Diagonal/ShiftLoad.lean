import Foulkes.FixedScale.Diagonal.Energy

namespace Foulkes.FixedScale.Diagonal
open Finset Real Foulkes.Finite LargeBox
noncomputable section

variable {k d : ℕ}

def addLetter (i : Fin k) (α : InnerWeights k d) : InnerWeights k (d+1) :=
  ⟨fun j => α.val j + if j=i then 1 else 0, by
    refine mem_piAntidiag.mpr ⟨?_,by simp⟩
    rw [sum_add_distrib,(mem_piAntidiag.mp α.property).1]
    simp⟩

theorem addLetter_injective (i : Fin k) :
    Function.Injective (addLetter (d:=d) i) := by
  intro α β h
  apply Subtype.ext
  funext j
  exact Nat.add_right_cancel (congrArg (fun a : InnerWeights k (d+1) => a.val j) h)

theorem addLetter_surj (i : Fin k) (α : InnerWeights k (d+1)) (hα : 1 ≤ α.val i) :
    ∃ β : InnerWeights k d, addLetter i β = α := by
  let f (j : Fin k) := α.val j - if j=i then 1 else 0
  have hf (j : Fin k) : (if j=i then 1 else 0) ≤ α.val j := by
    by_cases h : j=i
    · simpa [h] using hα
    · simp [h]
  refine ⟨⟨f,mem_piAntidiag.mpr ⟨?_,by simp⟩⟩,Subtype.ext ?_⟩
  · unfold f
    rw [sum_tsub_distrib univ (fun j _ => hf j), (mem_piAntidiag.mp α.property).1]
    simp
  · funext j
    exact Nat.sub_add_cancel (hf j)

theorem sum_addLetter (i : Fin k) (F : InnerWeights k (d+1) → ℝ) :
    ∑ β : InnerWeights k d, F (addLetter i β) =
      ∑ α ∈ univ.filter (fun α : InnerWeights k (d+1) => 1 ≤ α.val i), F α := by
  rw [← sum_image (addLetter_injective i).injOn]
  congr 1
  ext α
  simp only [mem_image,mem_univ,true_and,mem_filter]
  exact ⟨fun ⟨β,hβ⟩ => by subst α; simp [addLetter],
    addLetter_surj i α⟩

theorem addLetter_log (i : Fin (k+1)) (α : InnerWeights (k+1) d) (u : ℝ) (v : Fin (k+1) → ℝ) :
    affineColorLog (addLetter i α) u v = affineColorLog α u v + v i := by
  unfold affineColorLog
  simp only [addLetter,Nat.cast_add,add_mul,sum_add_distrib,ite_mul,Nat.cast_ite,Nat.cast_one,
    Nat.cast_zero,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  ring

variable {r n : ℕ} {x : Configuration r}

theorem load_addLetter (z : Saddle x n (d+1)) (i : Fin (r+3)) :
    weight x i = ∑ α : InnerWeights (r+3) d, ((α.val i:ℝ)+1) *
      binaryDensity (affineColorLog α z.u z.v + z.v i) := by
  rw [← z.eqs.2.2 i]
  let F (α : InnerWeights (r+3) (d+1)) := (α.val i:ℝ) * binaryDensity (affineColorLog α z.u z.v)
  change ∑ α, F α = _
  have h : ∑ α, F α = ∑ α ∈ univ.filter (fun α : InnerWeights (r+3) (d+1) => 1 ≤ α.val i), F α := by
    symm
    apply sum_subset (subset_univ _)
    intro α _ hα
    have h0 : α.val i = 0 := by simp at hα; omega
    simp [F,h0]
  rw [h,← sum_addLetter]
  apply sum_congr rfl
  intro α _
  simp [F,addLetter_log,show (addLetter i α).val i = α.val i + 1 by simp [addLetter]]

theorem load_shifted (z : Saddle x n d) {b : ℕ} (hb : d-1 ≤ b) (i : Fin (r+1)) :
    weight x i.succ.succ =
      tableSum (r+1) b (d-1) (fun f j => ((f i:ℝ)+1) *
        binaryDensity (logAt z f j + z.v i.succ.succ)) := by
  rw [← sum_atoms hb]
  simp only [logAt,logAtom_atom _ z.u z.v z.eqs.1]
  generalize hd : d-1 = m at *
  have he : m+1 = d := by have := z.d_pos; omega
  subst d
  exact load_addLetter z _

end
end Foulkes.FixedScale.Diagonal
