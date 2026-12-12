import Foulkes.Transition.ReferenceLoadShell

namespace Foulkes.FixedScale.Transition

open Finset Real Spatial Foulkes.Finite
open scoped BigOperators Classical
noncomputable section

private def singletonPartAtom {k d : ℕ} (hd : 1 ≤ d) (i : Fin k) : Spatial.Atom k d := by
  refine ⟨Fin.cons (d-1) (fun j => if j=i then 1 else 0),mem_piAntidiag.mpr ⟨?_,by simp⟩⟩
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sum_ite_eq',mem_univ,ite_true]
  exact Nat.sub_add_cancel hd

private theorem singletonPartAtom_part {k d : ℕ} (hd : 1 ≤ d) (i j : Fin k) :
    part (singletonPartAtom hd i) j = if j=i then 1 else 0 := rfl

/-- Restoring the singleton colors changes each reference load by
only the geometric mean in its own coordinate. -/
theorem referenceLoad_one_sub_two {k d : ℕ} (hd : 1 ≤ d) (u : ℝ) (v : Fin k → ℝ) (i : Fin k) :
    load (parts k d 1) u v i-load (parts k d 2) u v i = binaryDensity (u+v i) := by
  let S := (parts k d 1).filter fun α => ¬2 ≤ ∑ j, part α j
  have hS : (parts k d 1).filter (fun α => 2 ≤ ∑ j,part α j) = parts k d 2 := by
    ext α
    simp only [parts,mem_filter,mem_univ,true_and]
    omega
  let f (α : Spatial.Atom k d) := (part α i:ℝ)*binaryDensity (logAt α u v)
  change (∑ α ∈ parts k d 1, f α)-(∑ α ∈ parts k d 2, f α) = _
  rw [← hS,← sum_filter_add_sum_filter_not (parts k d 1) (fun α => 2 ≤ ∑ j,part α j)]
  rw [add_sub_cancel_left]
  change (∑ α ∈ S, f α) = _
  let e := singletonPartAtom hd i
  have hmean : ∑ j,part e j = 1 := by
    simp only [e,singletonPartAtom_part,sum_ite_eq',mem_univ,ite_true]
  have he : e ∈ S := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [hmean]⟩,by rw [hmean]; decide⟩
  rw [sum_eq_single e]
  · have hlog : logAt e u v = u+v i := by
      simp only [logAt,e,singletonPartAtom_part,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,
        one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    rw [show f e = binaryDensity (u+v i) by
      unfold f
      rw [hlog,show part e i = 1 by simp [e,singletonPartAtom_part],Nat.cast_one,one_mul]]
  · intro α hα hne
    have ht : ∑ j,part α j = 1 := by
      have h1 := (mem_filter.mp (mem_filter.mp hα).1).2
      have h2 := (mem_filter.mp hα).2
      omega
    have hz : part α i = 0 := by
      by_contra! hi
      apply hne
      apply part_injective
      funext j
      rw [show part e j = if j=i then 1 else 0 from singletonPartAtom_part hd i j]
      split_ifs with hij
      · subst j
        have h₀ := single_le_sum (f:=part α) (fun _ _ => Nat.zero_le _) (mem_univ i)
        omega
      · have hrest := single_le_sum (s:=univ.erase i) (f:=part α) (fun _ _ => Nat.zero_le _)
          (mem_erase.mpr ⟨hij,mem_univ j⟩)
        rw [← sum_erase_add _ _ (mem_univ i)] at ht
        omega
    simp [f,hz]
  · exact fun hne => False.elim (hne he)

theorem referenceLoad_one_sub_two_zero {k d : ℕ} (hd : 1 ≤ d) (v : Fin k → ℝ)
    (hv : ∀ i, v i < 0) (i : Fin k) :
    load (parts k d 1) 0 v i-load (parts k d 2) 0 v i = width v i-1 := by
  rw [referenceLoad_one_sub_two hd,zero_add,← width_div hv,binaryDensity,width,div_eq_mul_inv]

end
end Foulkes.FixedScale.Transition
