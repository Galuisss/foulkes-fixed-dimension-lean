import Foulkes.FixedScale.RealSaddle

namespace Foulkes.FixedScale
open Finset Foulkes.Finite Real
noncomputable section
variable {r n d : ℕ}

namespace ColorMove
def move (i j : Fin r) (_h : i ≠ j) (k : ℕ) (α : InnerWeights r d)
    (hk : k ≤ α.val i) : InnerWeights r d :=
  ⟨fun l => (α.val l - if l=i then k else 0) + if l=j then k else 0, by
    apply mem_piAntidiag.mpr
    have hs := (mem_piAntidiag.mp α.property).1
    have ha (l : Fin r) : (if l=i then k else 0) ≤ α.val l := by
      split_ifs with he
      · exact he.symm ▸ hk
      · exact Nat.zero_le _
    refine ⟨?_,by simp⟩
    rw [sum_add_distrib,sum_tsub_distrib univ (fun l _ => ha l),hs]
    have := hk.trans ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hs)
    simp; omega⟩

theorem injective {i j : Fin r} {h : i ≠ j} {k : ℕ} {α β : InnerWeights r d}
    {hα : k ≤ α.val i} {hβ : k ≤ β.val i} (he : move i j h k α hα = move i j h k β hβ) :
    α = β := by
  apply Subtype.ext
  funext l
  have he' := congrArg (fun γ : InnerWeights r d => γ.val l) he
  simp only [move,add_left_inj] at he'
  split at he' <;> first | simpa using he' | subst l; omega

theorem sum_move (i j : Fin r) (h : i ≠ j) (k : ℕ) (α : InnerWeights r d)
    (hk : k ≤ α.val i) (v : Fin r → ℝ) :
    ∑ l, (((move i j h k α hk).val l:ℝ) * v l) =
      ∑ l, ((α.val l:ℝ)*v l) + k*(v j-v i) := by
  have ha (l : Fin r) : (if l=i then k else 0) ≤ α.val l := by
    split_ifs with he
    · exact he.symm ▸ hk
    · exact Nat.zero_le _
  simp only [move,Nat.cast_add,Nat.cast_sub (ha _),Nat.cast_ite,Nat.cast_zero,
    add_mul,sub_mul,ite_mul,zero_mul,sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  ring

theorem density_shift {A B : ℝ} (hA : A < 0) (hB : B ≤ 0) :
    binaryDensity (A+B) ≤ exp B * binaryDensity A := by
  have h : exp (A+B) ≤ exp A := exp_le_exp.mpr (add_le_of_nonpos_right hB)
  rw [binaryDensity,binaryDensity,← mul_div_assoc,mul_comm (exp B),← exp_add]
  exact div_le_div_of_nonneg_left (exp_pos _).le (sub_pos.mpr (exp_lt_one_iff.mpr hA))
    (sub_le_sub_left h _)

theorem load_le {w v : Fin (r+1) → ℝ} {u : ℝ} (hs : EulerSaddleEquations d w u v)
    (hsize : ∑ i, w i = (d:ℝ)*n) (hd : 0 < d) (i : Fin (r+1)) (hi : i ≠ 0) (hv : v i ≤ 0) :
    w i ≤ exp (v i) * (w i + n) := by
  let f (α : InnerWeights (r+1) d) := binaryDensity (affineColorLog α u v)
  let S := univ.filter (fun α : InnerWeights (r+1) d => 1 ≤ α.val i)
  let p (a : ↥S) := move i 0 hi 1 a.val (mem_filter.mp a.property).2
  have hp : Function.Injective p := fun _ _ e => Subtype.ext (injective e)
  have hf (α : InnerWeights (r+1) d) : 0 ≤ f α :=
    div_nonneg (exp_pos _).le (sub_pos.mpr (exp_lt_one_iff.mpr (hs.2.1 _))).le
  have he : w i = ∑ α : ↥S, (α.val.val i:ℝ) * f α.val := by
    rw [← hs.2.2 i, sum_coe_sort S (fun α => (α.val i:ℝ) * f α)]
    symm
    apply sum_subset (subset_univ _)
    intro α _ hα
    have hl : α.val i = 0 := by simp [S] at hα; omega
    simp [hl]
  let g (α : InnerWeights (r+1) d) := ((α.val i:ℝ)+1) * f α
  have hg : ∑ α, g α = w i + (n:ℝ) := by
    simp only [g,add_mul,one_mul,sum_add_distrib]
    exact congrArg₂ (· + ·) (hs.2.2 _) (eulerSaddleEquations_count hd hs hsize)
  calc
    _ = _ := he
    _ ≤ ∑ α : ↥S, exp (v i) * g (p α) := by
      apply sum_le_sum
      intro α _
      have hα : 1 ≤ α.val.val i := (mem_filter.mp α.property).2
      have harg : affineColorLog (p α) u v + v i = affineColorLog α.val u v := by
        rw [affineColorLog,affineColorLog]
        unfold p
        rw [sum_move,hs.1]; push_cast; ring
      have hsh : f α.val ≤ exp (v i) * f (p α) := by
        unfold f; rw [← harg]; exact density_shift (hs.2.1 _) hv
      have heq : ((p α).val i:ℝ)+1 = α.val.val i := by
        simp [p,move,hi,Nat.cast_sub hα]
      unfold g
      rw [heq,mul_left_comm]
      exact mul_le_mul_of_nonneg_left hsh (Nat.cast_nonneg _)
    _ = exp (v i) * ∑ α ∈ univ.image p, g α := by rw [sum_image hp.injOn,mul_sum]
    _ ≤ _ := by
      rw [← hg]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun α _ _ => mul_nonneg (by positivity) (hf α))) (exp_pos _).le

end ColorMove
end
end Foulkes.FixedScale
