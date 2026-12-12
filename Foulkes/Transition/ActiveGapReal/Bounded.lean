import Foulkes.Transition.ActiveGapReal.Shell
import Foulkes.Transition.ActiveReal.Axis

namespace Foulkes.FixedScale.Transition.ActiveGapReal

open Finset Real Spatial
noncomputable section

variable {r : ℕ}

/-- The positive-color mean controls the comparison radius at the true
count center with a fixed multiplicative margin. -/
theorem bounded_target_proxy {q : Configuration r} {n : ℕ} {x : Sample r}
    (hx : ActiveReal.Centered q n q.a x) {κ : ℝ}
    (hc : ∀ i : Fin (r+1), x.z.v i.succ < x.z.v 0)
    (hden : exp (-κ/8) ≤ 1-largestShellWeight q.a x.u x.z.v)
    (hpole : 1-exp x.u+2*(-x.z.v 0) ≤ (1-exp x.u)*exp (κ/8))
    (hsurplus : log (colorFactor x.z.v)+κ ≤
      (-x.z.v 0)*ActiveReal.positiveMean q.a x.u x.z.v) :
    exp ((n:ℝ)*x.z.v 0)*colorFactor x.z.v ≤ (1-exp x.u)*exp (-3*κ/4) := by
  let v := x.z.v
  let τ := -v 0
  let δ := 1-exp x.u
  let W := largestShellWeight q.a x.u v
  let s := ActiveReal.axisMean q.a x.u (v 0)
  let p := ActiveReal.positiveMean q.a x.u v
  have hδ : 0 ≤ δ := sub_nonneg.mpr (exp_le_one_iff.mpr x.z.count)
  have hden' : 0 < 1-W := (exp_pos _).trans_le hden
  have hsecond : 0 < 1-exp (x.u+2*v 0) := sub_pos.mpr (exp_lt_one_iff.mpr (by
    have hu := x.z.count
    have hv := x.z.neg 0
    change x.u+2*x.z.v 0 < 0
    linarith only [hu,hv]))
  have hl := ActiveReal.axisMean_lower_log x.z.count (x.z.neg 0) q.a_ge_two
  change log (1-W)-log (1-exp (x.u+2*v 0)) ≤ τ*s at hl
  have hI := exp_le_exp.mpr (show log (1-W)+v 0*s ≤ log (1-exp (x.u+2*v 0)) by
    unfold τ at hl; linarith only [hl])
  rw [exp_add,exp_log hden',exp_log hsecond] at hI
  have ht : 1-exp (x.u+2*v 0) ≤ δ+2*τ := by
    unfold δ τ
    rw [exp_add]
    have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (2*v 0)) (exp_pos x.u).le
    have h₂ := mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr x.z.count)
      (show 0 ≤ 2*(-v 0) by have hv := x.z.neg 0; change 0 ≤ 2*(-x.z.v 0); linarith only [hv])
    linarith only [h₁,h₂]
  have hs : exp (v 0*s) ≤ δ*(exp (κ/8)*exp (κ/8)) := by
    have hh := (mul_le_mul_of_nonneg_right hden (exp_pos (v 0*s)).le).trans
      (hI.trans (ht.trans hpole))
    apply le_of_mul_le_mul_left _ (exp_pos (-κ/8))
    refine hh.trans_eq ?_
    change δ*exp (κ/8) = exp (-κ/8)*(δ*(exp (κ/8)*exp (κ/8)))
    have he : exp (-κ/8)*exp (κ/8) = 1 := by
      rw [← exp_add,show -κ/8+κ/8=0 by ring,exp_zero]
    calc
      _ = (exp (-κ/8)*exp (κ/8))*(δ*exp (κ/8)) := by rw [he,one_mul]
      _ = _ := by ring
  have hm := ActiveReal.mean_eq_positive_add_axis q.a x.u v
  have hmean : mean (parts (r+2) q.a 2) x.u v = (n:ℝ) := by
    have h' := hx.mean
    change mean (parts (r+2) x.d 2) x.u v = _ at h'
    exact (congrArg (fun d : ℕ => mean (parts (r+2) d 2) x.u v) hx.degree).symm.trans h'
  rw [hmean] at hm
  have hn : (n:ℝ)*v 0 = v 0*s+v 0*p := by
    rw [hm]
    unfold p s
    ring
  have hlow : exp (v 0*p)*colorFactor v ≤ exp (-κ) := by
    change log (colorFactor v)+κ ≤ τ*p at hsurplus
    rw [← exp_log (colorFactor_pos hc),← exp_add]
    apply exp_le_exp.mpr
    unfold τ at hsurplus
    linarith only [hsurplus]
  rw [hn,exp_add,mul_assoc]
  refine (mul_le_mul hs hlow (mul_nonneg (exp_pos _).le (colorFactor_pos hc).le)
    (mul_nonneg hδ (by positivity))).trans_eq ?_
  have he : exp (κ/8)*exp (κ/8)*exp (-κ) = exp (-3*κ/4) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  rw [← he]
  ring

/-- Transfer the margin at the target point to a shell evaluated at the
same point or at a nearby real source saddle. -/
theorem bounded_shell_unit {n : ℕ} {target source : Sample r}
    {j : ℕ} {κ : ℝ}
    (hproxy : exp ((n:ℝ)*target.z.v 0)*colorFactor target.z.v ≤
      (1-exp target.u)*exp (-3*κ/4))
    (hsource : largestShellWeight j source.u source.z.v ≤
      exp (κ/16)*exp ((n:ℝ)*target.z.v 0))
    (hc : ∀ i : Fin (r+1), source.z.v i.succ < source.z.v 0)
    (hcolors : colorFactor source.z.v ≤ exp (κ/16)*colorFactor target.z.v)
    (hden : exp (-κ/8) ≤ 1-largestShellWeight j source.u source.z.v) :
    largestShellWeight j source.u source.z.v/(1-largestShellWeight j source.u source.z.v) *
      colorFactor source.z.v ≤ (1-exp target.u)*exp (-κ/2) := by
  let W := largestShellWeight j source.u source.z.v
  have hp : 0 < 1-W := (exp_pos _).trans_le hden
  have hInv : (1-W)⁻¹ ≤ exp (κ/8) := by
    have h := inv_anti₀ (exp_pos (-κ/8)) hden
    rwa [show -κ/8 = -(κ/8) by ring,exp_neg,inv_inv] at h
  have hprod := mul_le_mul hsource hcolors (colorFactor_pos hc).le (by positivity)
  have he := mul_le_mul_of_nonneg_left hproxy (show 0 ≤ exp (κ/16)*exp (κ/16) by positivity)
  have hh : W*colorFactor source.z.v ≤
      (exp (κ/16)*exp (κ/16))*((1-exp target.u)*exp (-3*κ/4)) := by
    exact (hprod.trans_eq (by ring)).trans he
  have hδ : 0 ≤ 1-exp target.u := sub_nonneg.mpr (exp_le_one_iff.mpr target.z.count)
  rw [div_eq_mul_inv,mul_right_comm]
  refine (mul_le_mul hh hInv (inv_nonneg.mpr hp.le) (by positivity)).trans_eq ?_
  have hExp : exp (κ/16)*exp (κ/16)*exp (-3*κ/4)*exp (κ/8) = exp (-κ/2) := by
    rw [← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  rw [← hExp]
  ring

theorem bounded_near_gain {q : Configuration r} {b : ℕ} {x : Sample r}
    (hab : q.a ≤ b) {κ : ℝ} (hκ : 0 < κ)
    (hproxy : exp ((b:ℝ)*x.z.v 0)*colorFactor x.z.v ≤
      (1-exp x.u)*exp (-3*κ/4))
    (hc : ∀ i : Fin (r+1), x.z.v i.succ < x.z.v 0)
    (hgap : (-x.z.v 0)*((b:ℝ)-q.a) ≤ κ/16)
    (hden : exp (-κ/8) ≤ 1-largestShellWeight q.a x.u x.z.v) :
    ((b:ℝ)-q.a)*(1-exp (-κ/2))*(1-exp x.u) ≤
      finiteAction q b q.a x.u x.z.v-finiteAction q q.a b x.u x.z.v := by
  have hu := x.z.count
  have hv := x.z.neg 0
  have hsource : largestShellWeight q.a x.u x.z.v ≤
      exp (κ/16)*exp ((b:ℝ)*x.z.v 0) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    linarith only [hgap,hu,hv]
  have hcolors : colorFactor x.z.v ≤ exp (κ/16)*colorFactor x.z.v :=
    le_mul_of_one_le_left (colorFactor_pos hc).le
      (one_le_exp_iff.mpr (div_nonneg hκ.le (by norm_num)))
  have hunit := bounded_shell_unit (target:=x) (source:=x) hproxy hsource hc hcolors hden
  have hs := finitePressure_shell_bound ((by decide : 1 ≤ 2).trans q.a_ge_two) hab hu hv hc
  have hW : 0 < 1-largestShellWeight q.a x.u x.z.v := (exp_pos _).trans_le hden
  have hnonneg : 0 ≤ largestShellWeight q.a x.u x.z.v/(1-largestShellWeight q.a x.u x.z.v) *
      colorFactor x.z.v :=
    mul_nonneg (div_nonneg (exp_pos _).le hW.le) (colorFactor_pos hc).le
  have hP : finitePressure b x.u x.z.v-finitePressure q.a x.u x.z.v ≤
      ((b:ℝ)-q.a)*((1-exp x.u)*exp (-κ/2)) := by
    rw [mul_assoc] at hs
    refine hs.trans ((mul_le_mul_of_nonneg_right (min_le_left _ _) hnonneg).trans ?_)
    rw [Nat.cast_sub hab]
    exact mul_le_mul_of_nonneg_left hunit (sub_nonneg.mpr (Nat.cast_le.mpr hab))
  have hτ : 1-exp x.u ≤ -x.u := by linarith only [add_one_le_exp x.u]
  have hh := mul_le_mul_of_nonneg_left hτ (sub_nonneg.mpr (Nat.cast_le.mpr hab))
  rw [same_point_gain]
  linarith only [hP,hh]

theorem bounded_adjacent_gain {q : Configuration r} {j : ℕ} {x y x' y' : Sample r}
    (hja : q.a ≤ j) {κ : ℝ}
    (hT : ActiveReal.Centered q j q.a x')
    (hS : ActiveReal.Centered q q.a (j+1) y')
    (hproxy : exp (((j:ℝ)+1)*x.z.v 0)*colorFactor x.z.v ≤
      (1-exp x.u)*exp (-3*κ/4))
    (hc : ∀ i : Fin (r+1), y.z.v i.succ < y.z.v 0)
    (hhead : ((j:ℝ)+1)*(y.z.v 0-x.z.v 0) ≤ κ/16)
    (hcolors : colorFactor y.z.v ≤ exp (κ/16)*colorFactor x.z.v)
    (hden : exp (-κ/8) ≤ 1-largestShellWeight j y.u y.z.v) :
    (1-exp (-κ/2))*(1-exp x.u) ≤
      (finiteAction q (j+1) q.a x.u x.z.v-finiteAction q q.a (j+1) y'.u y'.z.v) -
        (finiteAction q j q.a x'.u x'.z.v-finiteAction q q.a j y.u y.z.v) := by
  have hsource : largestShellWeight j y.u y.z.v ≤ exp (κ/16)*exp (((j+1:ℕ):ℝ)*x.z.v 0) := by
    rw [← exp_add,Nat.cast_add,Nat.cast_one]
    apply exp_le_exp.mpr
    linarith only [hhead,y.z.count]
  have hproxy' : exp (((j+1:ℕ):ℝ)*x.z.v 0)*colorFactor x.z.v ≤
      (1-exp x.u)*exp (-3*κ/4) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hproxy
  have hh := bounded_shell_unit hproxy' hsource hc hcolors hden
  have hs := finitePressure_shell_bound (((by decide : 1 ≤ 2).trans q.a_ge_two).trans hja)
    (Nat.le_succ j) y.z.count (y.z.neg 0) hc
  have hW : 0 < 1-largestShellWeight j y.u y.z.v := (exp_pos _).trans_le hden
  have hfac : 0 ≤ largestShellWeight j y.u y.z.v/(1-largestShellWeight j y.u y.z.v)*colorFactor y.z.v :=
    mul_nonneg (div_nonneg (exp_pos _).le hW.le) (colorFactor_pos hc).le
  rw [show j+1-j=1 by omega,Nat.cast_one,mul_assoc] at hs
  have hpressure := hs.trans ((mul_le_of_le_one_left hfac (min_le_left _ _)).trans hh)
  apply adjacent_gain_of_shell hT hS
  linarith only [hpressure,add_one_le_exp x.u]

/-- Sum the adjacent gains on the full width interval. -/
theorem bounded_path_gain {q : Configuration r} {b : ℕ} (hab : q.a ≤ b)
    (x y : ℕ → Sample r)
    (hx : ∀ j ∈ Icc q.a b, ActiveReal.Centered q j q.a (x j))
    (hy : ∀ j ∈ Icc q.a b, ActiveReal.Centered q q.a j (y j))
    {σ : ℝ}
    (hstep : ∀ j ∈ Ico q.a b,
      σ ≤ (finiteAction q (j+1) q.a (x (j+1)).u (x (j+1)).z.v-
          finiteAction q q.a (j+1) (y (j+1)).u (y (j+1)).z.v) -
        (finiteAction q j q.a (x j).u (x j).z.v-finiteAction q q.a j (y j).u (y j).z.v)) :
    ((b:ℝ)-q.a)*σ ≤ finiteAction q b q.a (x b).u (x b).z.v -
      finiteAction q q.a b (y b).u (y b).z.v := by
  let F j := finiteAction q j q.a (x j).u (x j).z.v-finiteAction q q.a j (y j).u (y j).z.v
  have hx₀ := hx q.a (mem_Icc.mpr ⟨le_rfl,hab⟩)
  have hy₀ := hy q.a (mem_Icc.mpr ⟨le_rfl,hab⟩)
  have hzero : F q.a = 0 := sub_eq_zero.mpr (le_antisymm
    (centered_min hx₀ (y q.a).z.count (y q.a).z.neg)
    (centered_min hy₀ (x q.a).z.count (x q.a).z.neg))
  have h (j : ℕ) (hj : q.a ≤ j) (hjb : j ≤ b) : ((j:ℝ)-q.a)*σ ≤ F j := by
    induction j,hj using Nat.le_induction with
    | base => simp [hzero]
    | succ j hj ih =>
      have hs := hstep j (mem_Ico.mpr ⟨hj,Nat.lt_of_succ_le hjb⟩)
      have ht := ih ((Nat.le_succ j).trans hjb)
      change σ ≤ F (j+1)-F j at hs
      rw [Nat.cast_succ]
      linarith only [hs,ht]
  exact h b hab le_rfl

end
end Foulkes.FixedScale.Transition.ActiveGapReal
