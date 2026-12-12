import Foulkes.Transition.ActiveShell.Insertion
import Foulkes.FixedScale.Spatial.Inflation

namespace Foulkes.FixedScale.Transition.ActiveShell

open Finset Real Spatial
noncomputable section

variable {k a b : ℕ} {v : Fin (k+1) → ℝ} {u : ℝ}

def tailRatio (v : Fin (k+1) → ℝ) (j : Fin k) : ℝ := exp (v j.succ)/exp (v 0)

def tailVolume (v : Fin (k+1) → ℝ) : ℝ := ∏ j : Fin k, (1-tailRatio v j)⁻¹

def shellMass (v : Fin (k+1) → ℝ) (a b : ℕ) (u : ℝ) : ℝ :=
  ((b-a:ℕ):ℝ)*exp u*exp (v 0)^(a+1)*tailVolume v

theorem degree_le (α : Spatial.Atom (k+1) b) : degree α ≤ b :=
  (Nat.le_add_left _ _).trans_eq (part_total α)

private theorem shell_fiber_sum (a b : ℕ) (f : Fin k → ℕ → ℝ) (hf : ∀ i m, 0 ≤ f i m)
    (h : ℕ) :
    (∑ α ∈ (added (k+1) a b).filter (fun α => degree α = h),
        ∏ i : Fin k, f i (part α i.succ)) ≤
      ∏ i : Fin k, ∑ m ∈ range (b+1), f i m := by
  let S := (added (k+1) a b).filter (fun α => degree α = h)
  let tail (α : Spatial.Atom (k+1) b) (i : Fin k) := part α i.succ
  have hinj : Set.InjOn tail ↑S := by
    intro α hα β hβ heq
    apply part_injective
    have hh : degree α = degree β := (mem_filter.mp hα).2.trans (mem_filter.mp hβ).2.symm
    simp only [degree,Fin.sum_univ_succ (n:=k)] at hh
    have hs : ∑ i : Fin k, part α i.succ = ∑ i : Fin k, part β i.succ :=
      sum_congr rfl (fun i _ => congrFun heq i)
    simp only [hs,add_left_inj] at hh
    funext i
    cases i using Fin.cases with
    | zero => exact hh
    | succ i => exact congrFun heq i
  rw [prod_univ_sum]
  change (∑ α ∈ S, ∏ i, f i (tail α i)) ≤ _
  let F (x : Fin k → ℕ) := ∏ i, f i (x i)
  change (∑ α ∈ S, F (tail α)) ≤ ∑ x ∈ _, F x
  rw [← sum_image hinj]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨α,_,rfl⟩ := mem_image.mp hx
    exact Fintype.mem_piFinset.mpr fun j => mem_range.mpr (Nat.lt_succ_of_le (part_le α j.succ))
  · exact fun x _ _ => prod_nonneg fun i _ => hf i (x i)

private theorem shell_weight (α : Spatial.Atom (k+1) b) :
    exp (logAt α u v) = exp u*exp (v 0)^degree α*
      (∏ i : Fin k, (tailRatio v i)^part α i.succ) := by
  rw [logAt,exp_add,exp_sum,Fin.prod_univ_succ,degree,Fin.sum_univ_succ]
  simp only [exp_nat_mul,tailRatio,pow_add,← prod_pow_eq_pow_sum,← mul_assoc]
  rw [mul_assoc (exp u * exp (v 0) ^ part α 0),← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [← mul_pow,mul_div_cancel₀ _ (exp_pos _).ne']

/-- The geometric sum over the added degrees, with the short-color
weights summed independently. -/
def shellGeomMass (v : Fin (k+1) → ℝ) (a b : ℕ) (u : ℝ) : ℝ :=
  exp u*(∑ h ∈ Ico (a+1) (b+1), exp (v 0)^h)*tailVolume v

private theorem shell_sum_factor (a b : ℕ)
    (f : Fin k → ℕ → ℝ) (hf : ∀ i m, 0 ≤ f i m) :
    (∑ α ∈ added (k+1) a b, exp u * exp (v 0)^degree α *
       (∏ i : Fin k, f i (part α i.succ))) ≤
      exp u*(∑ h ∈ Ico (a+1) (b+1), exp (v 0)^h)*(∏ i : Fin k, ∑ m ∈ range (b+1), f i m) := by
  have hm (α) (hα : α ∈ added (k+1) a b) : degree α ∈ Ico (a+1) (b+1) :=
    mem_Ico.mpr ⟨(mem_added α).mp hα,Nat.lt_succ_of_le (degree_le α)⟩
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ h ∈ Ico (a+1) (b+1), exp u*exp (v 0)^h *
          (∏ i : Fin k, ∑ m ∈ range (b+1), f i m) := by
      apply sum_le_sum
      intro h _
      rw [show (∑ α ∈ (added (k+1) a b).filter (fun α => degree α = h),
          exp u * exp (v 0)^degree α * ∏ i : Fin k, f i (part α i.succ)) =
        ∑ α ∈ (added (k+1) a b).filter (fun α => degree α = h),
          exp u * exp (v 0)^h * ∏ i : Fin k, f i (part α i.succ) from
        sum_congr rfl (fun α hα => by rw [(mem_filter.mp hα).2]),
        ← mul_sum]
      exact mul_le_mul_of_nonneg_left (shell_fiber_sum a b f hf h) (by positivity)
    _ = _ := by rw [mul_sum,sum_mul]

theorem shellGeomMass_le (hv : ∀ i, v i < 0) (hr : ∀ j, tailRatio v j < 1) (a b : ℕ) :
    shellGeomMass v a b u ≤ shellMass v a b u := by
  have hsum : (∑ h ∈ Ico (a+1) (b+1), exp (v 0)^h) ≤ ((b-a:ℕ):ℝ)*exp (v 0)^(a+1) := calc
    _ ≤ ∑ h ∈ Ico (a+1) (b+1), exp (v 0)^(a+1) := sum_le_sum fun _ hh =>
      pow_le_pow_of_le_one (exp_pos _).le (exp_le_one_iff.mpr (hv 0).le) (mem_Ico.mp hh).1
    _ = _ := by rw [sum_const,Nat.card_Ico,nsmul_eq_mul,show b+1-(a+1)=b-a by omega]
  have hvol : 0 ≤ tailVolume v :=
    prod_nonneg fun j _ => inv_nonneg.mpr (sub_pos.mpr (hr j)).le
  unfold shellGeomMass shellMass
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (exp_pos u).le)
    hvol).trans_eq (by ring)

theorem shell_mass_geom_le (hr : ∀ j, tailRatio v j < 1) (a b : ℕ) :
    (∑ α ∈ added (k+1) a b, exp (logAt α u v)) ≤ shellGeomMass v a b u := by
  simp_rw [shell_weight]
  refine (shell_sum_factor a b (fun i n => tailRatio v i ^ n)
    (fun i n => pow_nonneg (by unfold tailRatio; positivity) n)).trans ?_
  unfold shellGeomMass tailVolume
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply prod_le_prod₀
  · exact fun j _ => sum_nonneg fun n _ => pow_nonneg (by unfold tailRatio; positivity) n
  · intro j _
    simpa using geom_zero (by unfold tailRatio; positivity) (hr j) 0 b

theorem shell_first_zero_geom_le (hr : ∀ j, tailRatio v j < 1) (a b : ℕ) :
    (∑ α ∈ added (k+1) a b, exp (logAt α u v)*(part α 0:ℝ)) ≤
      shellGeomMass v a b u*b := by
  exact (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (part_le α 0)) (exp_pos _).le) |>.trans
      (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (shell_mass_geom_le hr a b) (Nat.cast_nonneg _))

theorem shell_first_tail_geom_le (hr : ∀ j, tailRatio v j < 1) (a b : ℕ)
    (j : Fin k) :
    (∑ α ∈ added (k+1) a b, exp (logAt α u v)*(part α j.succ:ℝ)) ≤
      shellGeomMass v a b u*(tailRatio v j/(1-tailRatio v j)) := by
  let f (i : Fin k) (m : ℕ) := (if i=j then (m:ℝ) else 1)*tailRatio v i^m
  have hq (i : Fin k) : 0 ≤ tailRatio v i := by unfold tailRatio; positivity
  have hf (i : Fin k) (m : ℕ) : 0 ≤ f i m :=
    mul_nonneg (show 0 ≤ (if i=j then (m:ℝ) else 1) by split_ifs <;> positivity) (pow_nonneg (hq i) _)
  have hfac (α : Spatial.Atom (k+1) b) :
      exp (logAt α u v)*(part α j.succ:ℝ) =
        exp u * exp (v 0)^degree α * ∏ i : Fin k, f i (part α i.succ) := by
    rw [shell_weight]
    simp only [f,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true]
    ring
  simp_rw [hfac]
  refine (shell_sum_factor a b f hf).trans ?_
  have ht (i : Fin k) :
      (∑ m ∈ range (b+1), f i m) ≤
        (if i=j then tailRatio v j/(1-tailRatio v j) else 1)*(1-tailRatio v i)⁻¹ := by
    by_cases hij : i=j
    · subst i
      simp only [f,ite_true]
      simpa only [pow_one,Nat.zero_add,Nat.cast_zero,zero_add,one_pow,div_one,inv_one,mul_one,
        div_eq_mul_inv,pow_two,mul_assoc,mul_inv] using geom_one (hq j) (hr j) 0 b
    · simp only [f,hij,ite_false,one_mul]
      simpa using geom_zero (hq i) (hr i) 0 b
  have hp := prod_le_prod₀ (s:=univ) (fun i _ => sum_nonneg fun m _ => hf i m)
    (fun i _ => ht i)
  simp only [prod_mul_distrib,prod_ite_eq',mem_univ,ite_true] at hp
  unfold shellGeomMass tailVolume
  exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ exp u*∑ h ∈ Ico (a+1) (b+1), exp (v 0)^h)).trans_eq
    (by ring)

theorem shell_mass_le (hv : ∀ i, v i < 0) (hr : ∀ j, tailRatio v j < 1) (a b : ℕ) :
    (∑ α ∈ added (k+1) a b, exp (logAt α u v)) ≤ shellMass v a b u :=
  (shell_mass_geom_le hr a b).trans (shellGeomMass_le hv hr a b)

theorem shell_first_zero_le (hv : ∀ i, v i < 0) (hr : ∀ j, tailRatio v j < 1) (a b : ℕ) :
    (∑ α ∈ added (k+1) a b, exp (logAt α u v)*(part α 0:ℝ)) ≤
      shellMass v a b u*b :=
  (shell_first_zero_geom_le hr a b).trans
    (mul_le_mul_of_nonneg_right (shellGeomMass_le hv hr a b) (Nat.cast_nonneg b))

theorem shell_first_tail_le (hv : ∀ i, v i < 0) (hr : ∀ j, tailRatio v j < 1) (a b : ℕ)
    (j : Fin k) :
    (∑ α ∈ added (k+1) a b, exp (logAt α u v)*(part α j.succ:ℝ)) ≤
      shellMass v a b u*(tailRatio v j/(1-tailRatio v j)) :=
  (shell_first_tail_geom_le hr a b j).trans (mul_le_mul_of_nonneg_right
    (shellGeomMass_le hv hr a b) (div_nonneg (by unfold tailRatio; positivity)
      (sub_pos.mpr (hr j)).le))

end
end Foulkes.FixedScale.Transition.ActiveShell
