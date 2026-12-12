import Foulkes.Transition.ActiveGapReal.BoundedPoint
import Foulkes.Transition.ActiveGapReal.BoundedTilt

namespace Foulkes.FixedScale.Transition.ActiveGapReal

open Real Spatial
noncomputable section

variable {r d : ℕ}

theorem sqrt_real_exp (x : ℝ) : √(exp x) = exp (x/2) := by
  rw [sqrt_eq_rpow,← exp_mul]
  congr 1
  ring

theorem tilt_le_two_pole {u : ℝ} (hu : u ≤ 0) (h : 1-exp u ≤ 1/2) :
    -u ≤ 2*(1-exp u) := by
  let δ := 1-exp u
  have hδ : 0 ≤ δ := sub_nonneg.mpr (exp_le_one_iff.mpr hu)
  have hh := (log_one_sub_difference hδ (h.trans_lt (by norm_num : (1:ℝ)/2 < 1))).2
  have he : 1-δ = exp u := by unfold δ; ring
  rw [he,log_exp,sub_zero,log_one,zero_sub] at hh
  simp only [sub_zero] at hh
  refine hh.trans ?_
  have hp := div_le_div_of_nonneg_left hδ (by norm_num : (0:ℝ) < 1/2)
    (show (1:ℝ)/2 ≤ exp u from by linarith only [h])
  exact hp.trans_eq (by unfold δ; ring)

theorem head_tail_scale {q : Configuration r} {v : Fin (r+2) → ℝ} {C : ℝ}
    (hA : 0 < q.aScale) (hC : 0 < C) (hv : ∀ i,v i < 0)
    (hhi : width v 0 ≤ C*q.aScale) :
    exp ((q.a:ℝ)*v 0) ≤ exp (-q.hScale/C) := by
  have h₀ : 1/(C*q.aScale) ≤ -v 0 :=
    (div_le_iff₀ (mul_pos hC hA)).2
      ((width_lower hv 0).trans (mul_le_mul_of_nonneg_left hhi (neg_nonneg.mpr (hv 0).le)))
  have h := mul_le_mul_of_nonneg_left h₀ q.a_pos.le
  apply exp_le_exp.mpr
  have he : (q.a:ℝ)*(1/(C*q.aScale)) = q.hScale/C := by unfold Configuration.hScale; ring
  rw [he] at h
  calc
    _ = -((q.a:ℝ)*(-v 0)) := by ring
    _ ≤ -(q.hScale/C) := neg_le_neg h
    _ = _ := by ring

theorem largestShellWeight_le_head {q : Configuration r} {u : ℝ} {v : Fin (r+2) → ℝ} {C : ℝ}
    (hA : 0 < q.aScale) (hC : 0 < C) (hu : u ≤ 0) (hv : ∀ i,v i < 0)
    (hhi : width v 0 ≤ C*q.aScale) {j : ℕ} (hj : q.a ≤ j) :
    largestShellWeight j u v ≤ exp (-q.hScale/C) := by
  refine (exp_le_exp.mpr (show u+((j:ℝ)+1)*v 0 ≤ (q.a:ℝ)*v 0 by
    have hh : (q.a:ℝ) ≤ j := Nat.cast_le.mpr hj
    have h := mul_le_mul_of_nonpos_right hh (hv 0).le
    linarith only [h,hu,hv 0])).trans (head_tail_scale hA hC hv hhi)

theorem bounded_energy_decay_constants (r : ℕ) (M C D : ℝ) (hM : 0 ≤ M) (hC : 0 < C) :
    ∃ J > (0:ℝ), ∀ {q : Configuration r} {d : ℕ} {u : ℝ}
      (ref : ActiveReal.Reference q) (z : Saddle d (ActiveReal.loads q) u)
      (_hd : q.a ≤ d) (_hw : 2^(r+3) < ActiveReal.loads q 0) (_hm : -M ≤ u)
      (_hA : 0 < q.aScale) (_hhi : width ref.v 0 ≤ C*q.aScale)
      (_hhead : exp (-q.hScale/C) ≤ 1/2)
      (_hpole : 1-exp u ≤ exp D*exp (-q.hScale/C))
      (_hsmall : 1-exp u ≤ 1/2),
      energy (parts (r+2) d 2) u z.v u ref.v/q.scale ≤ J*exp (-q.hScale/(2*C)) := by
  let V := Saddle.volumeConstant r M*(r+3)
  let E := 1+2*(2^(r+2)*Saddle.lowerConstant r M)*V
  let L := 2^(r+4)*exp (1/2)
  let J := (r+2:ℝ)*E*V*(tiltMixedConstant*√(2*exp D)+L)
  have hV : 0 < V := by unfold V; exact mul_pos (Saddle.volumeConstant_pos r M) (by positivity)
  have hE : 0 < E := by unfold E; have := Saddle.lowerConstant_pos r M; positivity
  have hL : 0 < L := by unfold L; positivity
  have hmix := tiltMixedConstant_nonneg
  refine ⟨J,by unfold J; positivity,?_⟩
  intro q d u ref z hd hw hm hA hhi hhead hpole hsmall
  have hcap := (head_tail_scale hA hC ref.neg hhi).trans hhead
  rw [mul_comm] at hcap
  have h := bounded_reference_energy ref z hd hw hM hm hcap
  change _ ≤ (r+2:ℝ)*E*V*q.scale*(tiltMixedConstant*√(-u)+L*exp ((ref.v 0/2)*(q.a:ℝ))) at h
  have hs : √(-u) ≤ √(2*exp D)*exp (-q.hScale/(2*C)) := by
    have hh := (tilt_le_two_pole z.count hsmall).trans
      (mul_le_mul_of_nonneg_left hpole (by norm_num : (0:ℝ) ≤ 2))
    rw [← mul_assoc 2] at hh
    have hsq := sqrt_le_sqrt hh
    rw [sqrt_mul (by positivity : 0 ≤ 2*exp D),sqrt_real_exp] at hsq
    exact hsq.trans_eq (by congr 2; ring)
  have href : exp ((ref.v 0/2)*(q.a:ℝ)) ≤ exp (-q.hScale/(2*C)) := by
    have hh := log_le_log (exp_pos _) (head_tail_scale hA hC ref.neg hhi)
    rw [log_exp,log_exp] at hh
    apply exp_le_exp.mpr
    exact ((div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring)).trans_eq' (by ring)
  have higher := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hs hmix)
    (mul_le_mul_of_nonneg_left href hL.le))
    (show 0 ≤ (r+2:ℝ)*E*V*q.scale by have := q.scale_pos; positivity)
  refine (div_le_iff₀ q.scale_pos).2 (h.trans (higher.trans_eq ?_))
  unfold J
  ring

end
end Foulkes.FixedScale.Transition.ActiveGapReal
