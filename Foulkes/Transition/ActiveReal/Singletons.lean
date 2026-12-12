import Foulkes.Transition.ActiveReal.MeanChange
import Foulkes.Transition.CountColorBox

namespace Foulkes.FixedScale.Transition.ActiveReal

open Finset Real Spatial
open scoped Classical

noncomputable section

variable {r d : ℕ}

theorem positiveCountMean_eq_atom_mean (d : ℕ) (u : ℝ) (v : Fin (r+2) → ℝ) :
    positiveCountMean d (fun i => exp (v i)) u = mean (Box.positiveAtoms r d) u v := by
  unfold positiveCountMean mean
  symm
  rw [← sum_attach]
  apply Fintype.sum_equiv (positiveAlphabetEquivBox r d)
  intro α
  simp only [binaryDensity,logAt,exp_add,exp_sum,exp_nat_mul]
  rfl

theorem positiveCountMean_eq_positiveMean_add_singletons (hd : 1 ≤ d)
    (u : ℝ) (v : Fin (r+2) → ℝ) :
    positiveCountMean d (fun i => exp (v i)) u =
      positiveMean d u v + ∑ j : Fin (r+1), binaryDensity (u+v j.succ) := by
  rw [positiveCountMean_eq_atom_mean]
  let S := Box.positiveAtoms r d
  let P (α : Atom (r+2) d) := 2 ≤ ∑ i, part α i
  let f (α : Atom (r+2) d) := binaryDensity (logAt α u v)
  have hPos : S.filter P = positiveParts r d := by
    ext α
    constructor
    · intro h
      obtain ⟨hc,hp⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hp⟩,(mem_filter.mp hc).2⟩
    · intro h
      obtain ⟨hp,hc⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc⟩,(mem_filter.mp hp).2⟩
  have hSing : (∑ α ∈ S.filter (fun α => ¬ P α), f α) =
      ∑ j : Fin (r+1), binaryDensity (u+v j.succ) := by
    symm
    let F (j : Fin (r+1)) : Atom (r+2) d :=
      Box.Rectangle.complete (fun i => if i=j.succ then 1 else 0) (by simpa)
    have hF (j : Fin (r+1)) (i : Fin (r+2)) :
        part (F j) i = if i=j.succ then 1 else 0 := rfl
    have htot (j : Fin (r+1)) : ∑ i, part (F j) i = 1 := by simp only [hF,sum_ite_eq',mem_univ,ite_true]
    refine sum_bij (fun j _ => F j) ?_ ?_ ?_ ?_
    · intro j _
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_univ _,⟨j,?_⟩⟩,?_⟩
      · change 0 < part (F j) j.succ
        simp [hF]
      · simp [P,htot]
    · intro j _ k _ he
      have h := congrArg (fun α => part α j.succ) he
      have hk : j.succ = k.succ := by
        by_contra hne
        simp only [hF,ite_true,ite_eq_right hne] at h
        omega
      exact Fin.succ_injective _ hk
    · intro α hα
      obtain ⟨j,hj⟩ := (mem_filter.mp (mem_filter.mp hα).1).2
      change 0 < part α j.succ at hj
      have hA : ∑ i, part α i ≤ 1 := by
        have ht := (mem_filter.mp hα).2
        dsimp [P] at ht
        omega
      have hunit : part α j.succ = 1 := by
        have hh := (single_le_sum (f:=part α) (s:=univ) (fun _ _ => Nat.zero_le _) (mem_univ j.succ)).trans hA
        omega
      have hsum : ∑ i ∈ univ.erase j.succ, part α i = 0 := by
        rw [← add_sum_erase _ _ (mem_univ j.succ),hunit] at hA
        omega
      refine ⟨j,mem_univ _,part_injective (funext fun i => ?_)⟩
      by_cases hi : i=j.succ
      · subst i
        simp [hF,hunit]
      · have hb := single_le_sum (f:=part α) (fun _ _ => Nat.zero_le _)
          (mem_erase.mpr ⟨hi,mem_univ _⟩)
        rw [hF,ite_eq_right hi,hsum] at *
        omega
    · intro j _
      simp only [f,logAt,hF,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ite_mul,zero_mul,
        one_mul,sum_ite_eq',mem_univ,ite_true]
  calc
    mean S u v = (∑ α ∈ S.filter P, f α)+(∑ α ∈ S.filter (fun α => ¬ P α), f α) :=
      (sum_filter_add_sum_filter_not S P f).symm
    _ = _ := by rw [hPos,hSing]; rfl

theorem singletonMean_le {u : ℝ} (hu : u ≤ 0) {v : Fin (r+2) → ℝ}
    (hv : ∀ i, v i < 0) (hs : Antitone v) :
    (∑ j : Fin (r+1), binaryDensity (u+v j.succ)) ≤ (r+1:ℝ)*(width v 1-1) := by
  have h (j : Fin (r+1)) : binaryDensity (u+v j.succ) ≤ width v 1-1 := by
    have hj : (1:Fin (r+2)) ≤ j.succ := by change 1 ≤ j.val+1; omega
    rw [← width_div hv 1]
    exact Color.density_le (by linarith only [hu,hs hj]) (hv 1)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    using sum_le_sum (s:=univ) (fun j _ => h j)

end
end Foulkes.FixedScale.Transition.ActiveReal
