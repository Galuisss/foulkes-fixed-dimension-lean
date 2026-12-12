import Foulkes.Transition.ActiveShell.Geometry

namespace Foulkes.FixedScale.Transition.ActiveShell

open Finset Real Spatial Walls Filter
open LargeBox (Phases)
open Saddle
noncomputable section

variable {r : ℕ}

private def countFactor (r : ℕ) (M : ℝ) :=
  √(volumeConstant r M/floorConstant r M)

private def letterFactor (r : ℕ) (M : ℝ) :=
  9*exp 1*√(lowerConstant r M)

private def phaseConstant (r : ℕ) (M : ℝ) :=
  2*(((r:ℝ)+5)*countFactor r M + ((r:ℝ)+2)*letterFactor r M)

private def deformationConstant (r : ℕ) := 18*exp 1*((r:ℝ)+2)

def shellConstant (r : ℕ) (M : ℝ) :=
  max (orbitBound r M*phaseConstant r M) (deformationConstant r)

theorem shellConstant_pos (r : ℕ) (M : ℝ) : 0 < shellConstant r M :=
  (show 0 < deformationConstant r by unfold deformationConstant; positivity).trans_le (le_max_right _ _)

def strength (x : Sample r) (b : ℕ) (M : ℝ) : ℝ :=
  shellConstant r M*shellScale x.z.v x.d b/(1-exp x.u)

private theorem inv_variance_sqrt_le (x : Sample r) {M : ℝ}
    (hw : 2^(r+3) < x.w 0) (hm : -M ≤ x.u) :
    1/√x.z.variance ≤ countFactor r M/√(volume x.z.v) := by
  rw [div_le_div_iff₀ (sqrt_pos.mpr x.z.variance_pos) (sqrt_pos.mpr x.z.volume_pos),
    one_mul,countFactor,← sqrt_mul (div_pos (volumeConstant_pos r M) (floorConstant_pos r M)).le]
  exact sqrt_le_sqrt (x.z.volume_variance hw hm)

private theorem y_div_mass_sqrt_le (x : Sample r) {M : ℝ}
    (hw : 2^(r+3) < x.w 0) (hm : -M ≤ x.u) (i : Fin (r+2)) :
    exp (x.z.v i)/√(x.z.mass i) ≤ √(lowerConstant r M)/√(volume x.z.v) := by
  rw [div_le_div_iff₀ (sqrt_pos.mpr (x.z.mass_pos i)) (sqrt_pos.mpr x.z.volume_pos),
    ← sqrt_mul (lowerConstant_pos r M).le,
    ← sqrt_sq (exp_pos (x.z.v i)).le,← sqrt_mul (sq_nonneg _)]
  apply sqrt_le_sqrt
  have h := x.z.amount_le hw hm i
  unfold amount at h
  rw [sq,mul_assoc]
  exact (mul_le_of_le_one_left (mul_nonneg (exp_pos _).le x.z.volume_pos.le) (exp_le_one_iff.mpr (x.z.neg i).le)).trans h

private theorem phaseBudget_le (x : Sample r) (b : ℕ) {M : ℝ} (hw : 2^(r+3) < x.w 0)
    (hm : -M ≤ x.u) (hu : x.u < 0) (h0 : 2 ≤ width x.z.v 0)
    (hsep : ∀ i : Fin (r+1), 4*width x.z.v i.succ ≤ width x.z.v 0) (V : Phases r) :
    phaseBudget x.z.v x.d b x.u (x.psi true V) (x.phi true V) ≤
      (phaseConstant r M*shellScale x.z.v x.d b/(1-exp x.u))/√(volume x.z.v)*‖V‖ := by
  let T := shellScale x.z.v x.d b
  let R := √(volume x.z.v)
  let Δ := 1-exp x.u
  have hT : 0 ≤ T := zero_le_one.trans (shellScale_ge_one x.z.neg)
  have hR : 0 < R := sqrt_pos.mpr x.z.volume_pos
  have hΔ : 0 < Δ := sub_pos.mpr (exp_lt_one_iff.mpr hu)
  have hcount : 0 ≤ countFactor r M := sqrt_nonneg _
  have hletter : 0 ≤ letterFactor r M := by unfold letterFactor; positivity
  have hψ : |x.psi true V| ≤ countFactor r M/R*‖V‖ := by
    rw [Sample.psi,countPhase,ite_eq_left rfl,scale_eval,sizes,Fin.cons_zero,countSize,ite_eq_left rfl,
      abs_div,abs_of_pos (sqrt_pos.mpr x.z.variance_pos),div_eq_inv_mul,← one_div]
    exact mul_le_mul (inv_variance_sqrt_le x hw hm)
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm V 0) (abs_nonneg _) (by positivity)
  have hφ (i : Fin (r+2)) :
      letterMoment x.z.v x.d b x.u i*|x.phi true V i| ≤ letterFactor r M*T/R*‖V‖ := by
    rw [Sample.phi,angle,scale_eval,sizes,Fin.cons_succ,abs_div,abs_of_pos (x.z.lengths_pos i),
      lengths,div_eq_inv_mul,← mul_assoc,← div_eq_mul_inv,div_mul_eq_div_div]
    have hi : 0 ≤ letterMoment x.z.v x.d b x.u i :=
      letterMoment_nonneg (tailRatio_lt_one x.z.neg hsep) i
    have hθ := mul_le_mul_of_nonneg_left
      (show |V i.succ| ≤ ‖V‖ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm V i.succ)
      (div_nonneg (div_nonneg hi (x.z.width_pos i).le) (sqrt_nonneg (x.z.mass i)))
    refine hθ.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hL := div_le_div_of_nonneg_right (letterMoment_div_width_le (a:=x.d) (b:=b) x.z.neg hu.le h0 hsep i)
      (sqrt_nonneg (x.z.mass i))
    refine hL.trans ?_
    rw [mul_div_assoc,letterFactor]
    exact (mul_le_mul_of_nonneg_left (y_div_mass_sqrt_le x hw hm i) (by positivity)).trans_eq
      (by ring)
  have hsum : (∑ i, letterMoment x.z.v x.d b x.u i*|x.phi true V i|) ≤
      ((r:ℝ)+2)*(letterFactor r M*T/R*‖V‖) := by
    simpa [nsmul_eq_mul,Nat.cast_add] using sum_le_sum (s:=univ) (fun i _ => hφ i)
  have hC : countMoment x.z.v x.d b x.u * |x.psi true V| ≤
      ((r:ℝ)+4)*T*(countFactor r M/R*‖V‖) := by
    have hc := countMoment_le (a:=x.d) (b:=b) x.z.neg hu.le hsep
    have hc' : countMoment x.z.v x.d b x.u ≤ ((r:ℝ)+4)*T := by
      convert hc using 1
      push_cast
      ring
    exact mul_le_mul hc' hψ (abs_nonneg _) (by positivity)
  have hgap : 2*((b-x.d:ℕ):ℝ)*|x.psi true V| ≤
      2/Δ*T*(countFactor r M/R*‖V‖) := by
    have hΔ' : Δ ≤ 1 := sub_le_self _ (exp_pos _).le
    have hp : 2*((b-x.d:ℕ):ℝ) ≤ 2/Δ*T := calc
      _ ≤ 2*T := mul_le_mul_of_nonneg_left (shellScale_ge_gap x.z.neg) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hΔ).mpr
        (mul_le_of_le_one_right (by norm_num) hΔ')) hT
    exact mul_le_mul hp hψ (abs_nonneg _) (by positivity)
  unfold phaseBudget
  change _ + (2/Δ)*_ ≤ _
  refine (add_le_add hgap (mul_le_mul_of_nonneg_left (add_le_add hC hsum) (by positivity))).trans_eq ?_
  unfold phaseConstant T R Δ
  ring

private theorem deformationBudget_le (x : Sample r) (b : ℕ) (hu : x.u < 0)
    (h0 : 2 ≤ width x.z.v 0) (hsep : ∀ i : Fin (r+1), 4*width x.z.v i.succ ≤ width x.z.v 0) :
    deformationBudget x.z.v x.d b x.u ≤
      deformationConstant r*shellScale x.z.v x.d b/(1-exp x.u) := by
  let T := shellScale x.z.v x.d b
  have hT : 0 ≤ T := zero_le_one.trans (shellScale_ge_one x.z.neg)
  have hΔ := sub_pos.mpr (exp_lt_one_iff.mpr hu)
  have h (i : Fin (r+2)) : letterMoment x.z.v x.d b x.u i*slack x.z.v i ≤ 9*exp 1*T := by
    calc
      _ = letterMoment x.z.v x.d b x.u i/width x.z.v i := by
        rw [width,div_inv_eq_mul]; rfl
      _ ≤ 9*exp 1*T*exp (x.z.v i) := letterMoment_div_width_le x.z.neg hu.le h0 hsep i
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (x.z.neg i).le)
  have hsum : (∑ i, letterMoment x.z.v x.d b x.u i*slack x.z.v i) ≤ ((r:ℝ)+2)*(9*exp 1*T) := by
    simpa [nsmul_eq_mul,Nat.cast_add] using sum_le_sum (s:=univ) (fun i _ => h i)
  refine (mul_le_mul_of_nonneg_left hsum (div_nonneg (by norm_num) hΔ.le)).trans_eq ?_
  unfold deformationConstant T
  ring

theorem sample_insertion_bounds (x : Sample r) (b : ℕ) {M δ : ℝ}
    (hw : 2^(r+3) < x.w 0) (hm : -M ≤ x.u) (hu : x.u < 0) (h0 : 2 ≤ width x.z.v 0)
    (hsep : ∀ i : Fin (r+1), 4*width x.z.v i.succ ≤ width x.z.v 0)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4) (hsmall : strength x b M ^ 2 ≤ √(volume x.z.v))
    (V : Phases r) (σ : Equiv.Perm (Fin (r+2)))
    (hσ : ‖x.orbit true σ V‖ ≤ orbitBound r M*‖V‖)
    {p : Fin (r+2) → ℂ}
    (hp : p ∈ disk (x.z.v ∘ σ) (slack x.z.v ∘ σ) (δ/(1+‖V‖^2))) :
    ‖insertion x.d b x.u (x.psi true V) (x.phi true V) p‖ ≤ exp 1 ∧
    ‖insertion x.d b x.u (x.psi true V) (x.phi true V) p-1‖ ≤
      (exp 1+1)*(strength x b M/√(volume x.z.v))*(1+‖V‖^2) := by
  let H := 1+‖V‖^2
  let A := strength x b M/√(volume x.z.v)
  let B := strength x b M
  let U := x.orbit true σ V
  have hH : 0 < H := by unfold H; positivity
  have hH' : 1 ≤ H := le_add_of_nonneg_right (sq_nonneg _)
  have hR := sqrt_pos.mpr x.z.volume_pos
  have hΔ := sub_pos.mpr (exp_lt_one_iff.mpr hu)
  have hT : 0 ≤ shellScale x.z.v x.d b := zero_le_one.trans (shellScale_ge_one x.z.neg)
  have hU : 0 ≤ B := div_nonneg (mul_nonneg (shellConstant_pos r M).le hT) hΔ.le
  have hAB : A*B ≤ 1 := by
    change B/√(volume x.z.v)*B ≤ 1
    rw [div_mul_eq_mul_div,← sq,div_le_one hR]
    exact hsmall
  have hδ'' : δ/H ≤ 1/4 := (div_le_self hδ hH').trans hδ'
  rw [← insertion_comp_perm σ.symm x.d b x.u (x.psi true V) (x.phi true V) p,
    ← x.orbit_phi true σ V, ← x.orbit_psi true σ V]
  change ‖insertion x.d b x.u (x.psi true U) (x.phi true U) (p ∘ σ.symm)‖ ≤ exp 1 ∧
    ‖insertion x.d b x.u (x.psi true U) (x.phi true U) (p ∘ σ.symm) - 1‖ ≤ _
  have hp' := x.orbit_disk σ hp
  have hA : phaseBudget x.z.v x.d b x.u (x.psi true U) (x.phi true U) ≤ A*H := by
    have hP := phaseBudget_le x b hw hm hu h0 hsep U
    refine hP.trans ?_
    have hp₀ : 0 ≤ phaseConstant r M := by
      have := sqrt_nonneg (volumeConstant r M/floorConstant r M)
      have := sqrt_nonneg (lowerConstant r M)
      unfold phaseConstant countFactor letterFactor
      positivity
    have hV : ‖V‖ ≤ H := by unfold H; nlinarith [sq_nonneg (‖V‖-1)]
    have hx := mul_le_mul_of_nonneg_left (hσ.trans
      (mul_le_mul_of_nonneg_left hV (zero_le_one.trans (orbitBound_ge r M))))
      (show 0 ≤ (phaseConstant r M*shellScale x.z.v x.d b/(1-exp x.u))/√(volume x.z.v) by positivity)
    refine hx.trans ?_
    change _ ≤ (B/√(volume x.z.v))*H
    have hC : orbitBound r M*phaseConstant r M ≤ shellConstant r M := le_max_left _ _
    have h := mul_le_mul_of_nonneg_right hC hT
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h hΔ.le) hR.le) hH.le)
    ring
  have hB : (δ/H)*deformationBudget x.z.v x.d b x.u ≤ B/H := by
    have hd : deformationBudget x.z.v x.d b x.u ≤ B :=
      (deformationBudget_le x b hu h0 hsep).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hT) hΔ.le)
    have hδ₁ : δ ≤ 1 := hδ'.trans (by norm_num)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hd hδ).trans
      (mul_le_of_le_one_left hU hδ₁)) hH.le
  exact ⟨insertion_norm_le_exp_one x.z.neg hu hδ'' (div_nonneg hδ hH.le) hp'
    (tailRatio_lt_one x.z.neg hsep) _ _ hH hAB hA hB,
    (insertion_error x.z.neg hu hδ'' (div_nonneg hδ hH.le) hp'
      (tailRatio_lt_one x.z.neg hsep) _ _ hH hAB hA hB).trans_eq (by unfold A H; ring)⟩

theorem sample_insertion_error (x : Sample r) (b : ℕ) {M δ : ℝ}
    (hw : 2^(r+3) < x.w 0) (hm : -M ≤ x.u) (hu : x.u < 0) (h0 : 2 ≤ width x.z.v 0)
    (hsep : ∀ i : Fin (r+1), 4*width x.z.v i.succ ≤ width x.z.v 0)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4) (hsmall : strength x b M ^ 2 ≤ √(volume x.z.v))
    (V : Phases r) (σ : Equiv.Perm (Fin (r+2)))
    (hσ : ‖x.orbit true σ V‖ ≤ orbitBound r M*‖V‖)
    {p : Fin (r+2) → ℂ}
    (hp : p ∈ disk (x.z.v ∘ σ) (slack x.z.v ∘ σ) (δ/(1+‖V‖^2))) :
    ‖insertion x.d b x.u (x.psi true V) (x.phi true V) p-1‖ ≤
      (exp 1+1)*(strength x b M/√(volume x.z.v))*(1+‖V‖^2) :=
  (sample_insertion_bounds x b hw hm hu h0 hsep hδ hδ' hsmall V σ hσ hp).2

end
end Foulkes.FixedScale.Transition.ActiveShell
