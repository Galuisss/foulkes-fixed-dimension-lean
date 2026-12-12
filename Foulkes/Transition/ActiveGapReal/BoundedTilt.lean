import Foulkes.Transition.ActiveReal.Reference
import Foulkes.FixedScale.ShiftSparse.Pressure
import Foulkes.FixedScale.Spatial.Sensitivity

namespace Foulkes.FixedScale.Transition.ActiveGapReal

open Finset Real Filter Topology Spatial Foulkes.Finite
noncomputable section

variable {r d : ℕ}

private theorem tilt_kernel_le_sqrt {s : ℝ} (hs : 0 ≤ s) :
    1-exp (-s) ≤ √s := by
  rcases le_total s 1 with h|h
  · have h₁ : 1-exp (-s) ≤ s := by linarith only [add_one_le_exp (-s)]
    exact h₁.trans ((le_sqrt hs hs).mpr (by nlinarith only [mul_le_of_le_one_right hs h]))
  · exact (sub_le_self _ (exp_pos _).le).trans (by simpa only [sqrt_one] using sqrt_le_sqrt h)

private theorem inverse_three_halves_hasSum :
    HasSum (fun j : ℕ => ((j:ℝ)+1)^(-3/2:ℝ)) tiltMixedConstant := by
  apply Summable.hasSum
  have h := Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ) < -1)
  simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr h

/-- The fractional-power estimate for the count tilt is uniform even
on the head axis. The load error at each coordinate retains its own
factor width minus one. -/
theorem spatial_load_tilt_loss {k d : ℕ} {S : Finset (Spatial.Atom k d)}
    (hS : NonemptyParts S) {u : ℝ} (hu : u ≤ 0) {v : Fin k → ℝ}
    (hv : ∀ i,v i < 0) (i : Fin k) :
    let D := load S 0 v i-load S u v i
    0 ≤ D ∧ D ≤ (tiltMixedConstant*√(-u))*((width v i-1)*volume v) := by
  dsimp only
  let A := (width v i-1)*volume v
  let F (j : ℕ) := ∑ α ∈ S,(part α i:ℝ)*exp (logAt α 0 v)^(j+1)
  have hA : 0 ≤ A := mul_nonneg (sub_nonneg.mpr (width_ge hv i))
    (zero_le_one.trans (volume_ge hv))
  have hF (j : ℕ) : 0 ≤ F j := sum_nonneg (fun _ _ => by positivity)
  have hload (t : ℝ) (ht : t ≤ 0) :
      HasSum (fun j : ℕ => ∑ α ∈ S,(part α i:ℝ)*exp (logAt α t v)^(j+1))
        (load S t v i) := by
    apply hasSum_sum
    intro α hα
    exact (density_series (logAt_neg ht hv (hS α hα))).mul_left _
  have he (j : ℕ) : ∑ α ∈ S,(part α i:ℝ)*exp (logAt α u v)^(j+1) =
      exp (-(((j:ℝ)+1)*(-u)))*F j := by
    rw [mul_sum]
    apply sum_congr rfl
    intro α _
    have hh : logAt α u v = u+logAt α 0 v := by simp [logAt]
    rw [hh,exp_add,mul_pow,← exp_nat_mul]
    rw [show -(((j:ℝ)+1)*(-u)) = ((j+1:ℕ):ℝ)*u by push_cast; ring]
    ring
  have hs : HasSum (fun j : ℕ => (1-exp (-(((j:ℝ)+1)*(-u))))*F j)
      (load S 0 v i-load S u v i) := by
    apply ((hload 0 le_rfl).sub (hload u hu)).congr_fun
    intro j
    change _ = F j-(∑ α ∈ S,(part α i:ℝ)*exp (logAt α u v)^(j+1))
    rw [he,sub_mul,one_mul]
  constructor
  · exact hs.tsum_eq ▸ tsum_nonneg (fun j => mul_nonneg
      (sub_nonneg.mpr (exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg (by positivity) (neg_nonneg.mpr hu))))) (hF j))
  · have ht := inverse_three_halves_hasSum.mul_left (√(-u)*A)
    refine (hasSum_le ?_ hs ht).trans_eq (by ring)
    intro j
    let m : ℝ := (j:ℝ)+1
    have hm : 0 < m := by unfold m; positivity
    have hξ : 0 ≤ -u := neg_nonneg.mpr hu
    have hker := tilt_kernel_le_sqrt (mul_nonneg hm.le hξ)
    rw [sqrt_mul hm.le] at hker
    have hB : F j ≤ A/m^2 := by
      unfold F A m
      rw [← width_div hv i]
      simpa only [div_eq_mul_inv,one_mul] using box_first S le_rfl hv i j
    refine (mul_le_mul hker hB (hF j) (by positivity)).trans_eq ?_
    have hpow : (√m)/m^2 = m^(-3/2:ℝ) := by
      rw [sqrt_eq_rpow,← rpow_natCast,← rpow_sub hm]
      norm_num
    change (√m*√(-u))*(A/m^2) = √(-u)*A*m^(-3/2:ℝ)
    rw [← hpow]
    ring

/-- The two spatial saddles may have different width caps. Evaluating
both configurations of radii at the same count tilt avoids the
axis-only factor log a in the comparison. -/
theorem bounded_reference_energy {q : Configuration r} (ref : ActiveReal.Reference q)
    {u M : ℝ} (z : Saddle d (ActiveReal.loads q) u) (hd : q.a ≤ d)
    (hw : 2^(r+3) < ActiveReal.loads q 0) (hM : 0 ≤ M) (hm : -M ≤ u)
    (he : exp (ref.v 0*(q.a:ℝ)) ≤ 1/2) :
    let V := Saddle.volumeConstant r M*(r+3)
    let E := 1+2*(2^(r+2)*Saddle.lowerConstant r M)*V
    energy (parts (r+2) d 2) u z.v u ref.v ≤
      (r+2:ℝ)*E*V*q.scale *
        (tiltMixedConstant*√(-u) + (2^(r+4)*exp (1/2))*exp ((ref.v 0/2)*(q.a:ℝ))) := by
  dsimp only
  rw [energy_eq,sub_self,zero_mul,zero_add]
  let V := Saddle.volumeConstant r M*(r+3)
  let E := 1+2*(2^(r+2)*Saddle.lowerConstant r M)*V
  let C := 2^(r+4)*exp (1/2)
  let T := exp ((ref.v 0/2)*(q.a:ℝ))
  let P := tiltMixedConstant*√(-u)+C*T
  have hP : 0 ≤ P := by unfold P C T; have := tiltMixedConstant_nonneg; positivity
  have hV := (ActiveReal.volume_bounds q ref hw (neg_nonpos.mpr hM)).2
  change volume ref.v ≤ V*q.scale at hV
  have hE : 0 ≤ E := by
    have := Saddle.lowerConstant_pos r M
    unfold E V Saddle.volumeConstant
    positivity
  have hterm (i : Fin (r+2)) :
      (z.v i-ref.v i)*(load (parts (r+2) d 2) u z.v i-load (parts (r+2) d 2) u ref.v i) ≤
        E*(V*q.scale)*P := by
    let X := load (parts (r+2) d 2) 0 ref.v i-load (parts (r+2) d 2) u ref.v i
    let Y := load (parts (r+2) d 2) 0 ref.v i-load (parts (r+2) q.a 2) 0 ref.v i
    have hX := spatial_load_tilt_loss (nonsingleton (r+2) d) z.count ref.neg i
    have hY := ActiveReal.tail_load_bound hd ref.neg ref.strict.antitone (ref.large_head hw) he i
    change 0 ≤ Y ∧ Y ≤ C*T*((width ref.v i-1)*volume ref.v) at hY
    have h := (abs_sub X Y).trans (add_le_add
      ((abs_of_nonneg hX.1).trans_le hX.2) ((abs_of_nonneg hY.1).trans_le hY.2))
    rw [z.eqs i,← ref.eqs i]
    rw [show load (parts (r+2) q.a 2) 0 ref.v i-load (parts (r+2) d 2) u ref.v i = X-Y by
      unfold X Y; ring]
    calc
      _ ≤ |z.v i-ref.v i| * |X-Y| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |z.v i-ref.v i| * (P*((width ref.v i-1)*volume ref.v)) :=
        mul_le_mul_of_nonneg_left (h.trans_eq (by unfold P; ring)) (abs_nonneg _)
      _ = (|z.v i-ref.v i| * (width ref.v i-1))*volume ref.v*P := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (ActiveReal.reference_width_distance ref z hw hM hm i) hV ref.volume_pos.le hE) hP
  refine (sum_le_sum (s:=univ) (fun i _ => hterm i)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
  simp only [P,C,T,E,V]
  ring

end
end Foulkes.FixedScale.Transition.ActiveGapReal
