import Foulkes.Transition.ReferenceSaddle

namespace Foulkes.FixedScale.Transition

open Finset Real Spatial Foulkes.Finite
open scoped BigOperators Classical
noncomputable section

private def liftedSpatialAtom {k a b : ℕ} (hab : a ≤ b) (α : Spatial.Atom k a) : Spatial.Atom k b := by
  have hx : ∑ i, part α i ≤ b := (Nat.le_add_left _ _).trans ((part_total α).le.trans hab)
  refine ⟨Fin.cons (b-∑ i,part α i) (part α),mem_piAntidiag.mpr ⟨?_,by simp⟩⟩
  rw [Fin.sum_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ]
  exact Nat.sub_add_cancel hx

private theorem load_parts_filter_degree {k a b : ℕ} (hab : a ≤ b) (u : ℝ)
    (v : Fin k → ℝ) (i : Fin k) :
    load ((parts k b 1).filter fun α => (∑ j, part α j) ≤ a) u v i =
      load (parts k a 1) u v i := by
  symm
  unfold load
  refine sum_bij (fun α _ => liftedSpatialAtom hab α) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro α hα
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hα).2⟩,?_⟩
    change ∑ i, part α i ≤ a
    exact (Nat.le_add_left _ _).trans (part_total α).le
  · intro α _ β _ h
    apply part_injective
    exact congrArg (fun γ : Spatial.Atom k b => part γ) h
  · intro β hβ
    have hA := (mem_filter.mp hβ).2
    let α : Spatial.Atom k a := ⟨Fin.cons (a-∑ j,part β j) (part β),by
      apply mem_piAntidiag.mpr
      refine ⟨?_,by simp⟩
      rw [Fin.sum_univ_succ,Fin.cons_zero]
      simp only [Fin.cons_succ]
      exact Nat.sub_add_cancel hA⟩
    exact ⟨α,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hβ).1).2⟩,part_injective rfl⟩

/-- Removing the width cap in the real reference load creates exactly
the atoms of total non-first degree above the old cap. -/
theorem referenceLoad_degree_increment {k a b : ℕ} (hab : a ≤ b) (u : ℝ)
    (v : Fin k → ℝ) (i : Fin k) :
    load (parts k b 1) u v i-load (parts k a 1) u v i =
      load ((parts k b 1).filter fun α => a < ∑ j,part α j) u v i := by
  rw [← load_parts_filter_degree hab]
  unfold load
  simp_rw [← not_le]
  rw [← sum_filter_add_sum_filter_not (parts k b 1) (fun α => (∑ j, part α j) ≤ a)]
  abel

/-- The degree shell changes the reference load by an exponentially
small factor times a full geometric-box first moment. -/
theorem referenceLoad_degree_increment_le_of_cap {r a b : ℕ} (hab : a ≤ b) {u : ℝ} (hu : u ≤ 0)
    (v : Fin (r+2) → ℝ) {c : ℝ} (hc : c < 0) (hcap : ∀ j, v j ≤ c)
    (hsmall : exp (c*(a:ℝ)) ≤ 1/2) (i : Fin (r+2)) :
    let v' := fun j => v j-c/2
    let D := load (parts (r+2) b 1) u v i-load (parts (r+2) a 1) u v i
    0 ≤ D ∧ D ≤ 2*exp (u+(c/2)*(a:ℝ))*(exp (v' i)*width v' i*volume v') := by
  dsimp only
  rw [referenceLoad_degree_increment hab]
  let S := (parts (r+2) b 1).filter fun α => a < ∑ j,part α j
  let v' (j : Fin (r+2)) := v j-c/2
  have hv' (j : Fin (r+2)) : v' j < 0 := by
    dsimp only [v']
    linarith only [hc,hcap j]
  have htotal (α) (hα : α ∈ S) : (a:ℝ) ≤ ∑ j, (part α j:ℝ) := by
    exact_mod_cast (mem_filter.mp hα).2.le
  have hlog (α) (hα : α ∈ S) : exp (logAt α u v) ≤ 1/2 := by
    refine (exp_le_exp.mpr ?_).trans hsmall
    unfold logAt
    have h₁ := sum_le_sum (s:=univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (hcap j) (Nat.cast_nonneg (part α j)))
    rw [← sum_mul] at h₁
    have h₂ := mul_le_mul_of_nonpos_right (htotal α hα) (hc).le
    linarith only [h₁,h₂,hu]
  have hdens (α) (hα : α ∈ S) : binaryDensity (logAt α u v) ≤ 2*exp (logAt α u v) := by
    unfold binaryDensity
    have hα' := hlog α hα
    have hD : 0 < 1-exp (logAt α u v) := by linarith only [hα']
    rw [div_le_iff₀ hD,mul_assoc,mul_left_comm 2]
    exact le_mul_of_one_le_right (exp_pos _).le (by linarith only [hα'])
  have hrad (α) (hα : α ∈ S) : exp (logAt α u v) ≤
      exp (u+(c/2)*(a:ℝ))*exp (logAt α 0 v') := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    simp only [logAt,v',mul_sub,sum_sub_distrib,← sum_mul,zero_add]
    have h := mul_le_mul_of_nonpos_right (htotal α hα) (by linarith only [hc] : c/2 ≤ 0)
    linarith only [h]
  constructor
  · exact sum_nonneg fun α hα => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (exp_pos _).le
      (by linarith only [hlog α hα]))
  · unfold load
    refine (sum_le_sum (g:=fun α => 2*exp (u+(c/2)*(a:ℝ))*
      ((part α i:ℝ)*exp (logAt α 0 v'))) fun α hα => ?_).trans ?_
    · have hr := (hdens α hα).trans (mul_le_mul_of_nonneg_left (hrad α hα) (by norm_num : 0 ≤ (2:ℝ)))
      exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)).trans_eq (by ring)
    · rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [Nat.zero_add,pow_one,Nat.cast_zero,zero_add,one_pow,div_one,mul_one] using
        box_first S (u:=0) le_rfl hv' i 0


theorem referenceLoad_degree_increment_le {r a b : ℕ} (hab : a ≤ b) {u : ℝ} (hu : u ≤ 0)
    (v : Fin (r+2) → ℝ) (hv : ∀ j, v j < 0) (hsort : Antitone v)
    (hsmall : exp (v 0*(a:ℝ)) ≤ 1/2) (i : Fin (r+2)) :
    let v' := fun j => v j-v 0/2
    let D := load (parts (r+2) b 1) u v i-load (parts (r+2) a 1) u v i
    0 ≤ D ∧ D ≤ 2*exp (u+(v 0/2)*(a:ℝ))*(exp (v' i)*width v' i*volume v') :=
  referenceLoad_degree_increment_le_of_cap hab hu v (hv 0) (fun j => hsort (Fin.zero_le j)) hsmall i

end
end Foulkes.FixedScale.Transition
