import Foulkes.Transition.EmptyEndpoints.Finite
import Foulkes.Transition.EmptyEndpoints.Pole

namespace Foulkes.FixedScale.Transition.EmptyEndpoints

open Finset Filter Topology Real Spatial Foulkes.Finite

noncomputable section

private theorem eventual_exp_suppression {a : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (ha₀ : ∀ t, 0 < a t) (D c : ℝ) (hD : 0 < D) (hc : 0 < c) (N : ℝ) :
    ∀ᶠ t in atTop, D*(a t)^2*exp (-c*(a t)^(3/4:ℝ)) ≤ (a t)^(-N) := by
  let C := |log D|+|N+2|+1
  have hC : 0 < C := by unfold C; positivity
  have ht := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 3/4)).tendsto_div_nhds_zero.comp ha
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < c/C by positivity)),
    (tendsto_log_atTop.comp ha).eventually_ge_atTop 1] with t h hlog
  change 1 ≤ log (a t) at hlog
  have h' := (div_le_iff₀ (rpow_pos_of_pos (ha₀ t) (3/4:ℝ))).mp h.le
  have hh := mul_le_mul_of_nonneg_left h' hC.le
  have he : C*(c/C*(a t)^(3/4:ℝ)) = c*(a t)^(3/4:ℝ) := by field_simp [hC.ne']
  rw [he] at hh
  have he' : log D+(N+2)*log (a t) ≤ c*(a t)^(3/4:ℝ) := by
    have h₁ := mul_le_mul_of_nonneg_left hlog (abs_nonneg (log D))
    have h₂ := mul_le_mul_of_nonneg_right (le_abs_self (N+2)) (zero_le_one.trans hlog)
    unfold C at hh
    nlinarith only [hh,h₁,h₂,le_abs_self (log D),hlog]
  calc
    _ = exp (log D+2*log (a t)-c*(a t)^(3/4:ℝ)) := by
      rw [sub_eq_add_neg,exp_add,exp_add,exp_log hD,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,
        exp_nat_mul,exp_log (ha₀ t),neg_mul]
    _ ≤ (a t)^(-N) := by
      rw [show (a t)^(-N) = exp (log (a t)*(-N)) from rpow_def_of_pos (ha₀ t) (-N),exp_le_exp]
      linarith only [he']

/-- The omitted terms at either endpoint satisfy every prescribed
inverse-power bound relative to the true endpoint action. -/
theorem remainder_le_power_eventually {r : ℕ} (q : CaseSequence r) (n d J : ℕ → ℕ)
    (W w : ℕ → Fin (r+2) → ℝ) (s : ℕ → ℝ)
    (ha : Tendsto (fun t ↦ (q t).a) atTop atTop) {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ)
    (hx : ∀ᶠ t in atTop, (q t).a ≤ n t ∧ (n t:ℝ) ≤ K*((q t).a:ℝ)^2)
    (hGeom : ∀ᶠ t in atTop, (∀ i, w t i < 0) ∧ 0 ≤ s t ∧ s t ≤ (q t).a ∧
      (∀ i, endpointWeights (q t) i ≤ W t i) ∧ κ*(q t).a ≤ (J t:ℝ)+1-s t ∧
      positiveCountMean (d t) (fun i ↦ exp (w t i)) (axisCountDeriv (w t 0) (d t) (n t) (s t)) = s t)
    (hPole : ∀ᶠ t in atTop, ∀ i : Fin (r+1), ((q t).a:ℝ)^(-1/4:ℝ) ≤ 1-exp (w t i.succ)) (N : ℝ) :
    ∀ᶠ t in atTop, |CountCurve.remainder (q t) (n t) (d t) (J t)| ≤
      exp (endpointAction (n t) (d t) (W t) (w t) (s t))*((q t).a:ℝ)^(-N) := by
  let a (t : ℕ) : ℝ := (q t).a
  let c := tiltFraction κ*κ/2
  let D := K*weylConstant r
  have hc : 0 < c := div_pos (mul_pos (tiltFraction_pos hκ) hκ) (by norm_num)
  have hW : 0 < weylConstant r := by unfold weylConstant; positivity
  have hD : 0 < D := mul_pos hK hW
  have ha' : Tendsto a atTop atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  filter_upwards [hx,hGeom,hPole,eventual_exp_suppression ha' (fun t ↦ (q t).a_pos) D c hD hc N]
    with t ht hg hp hN
  obtain ⟨hw,hs₀,hs₁,hShift,hMargin,hStat⟩ := hg
  let P := endpointAction (n t) (d t) (W t) (w t) (s t)
  let δ := (a t)^(-1/4:ℝ)
  have hδ : 0 < δ := rpow_pos_of_pos (q t).a_pos _
  have hδ₁ : δ ≤ 1 := (hp 0).trans (sub_le_self _ (exp_pos _).le)
  have he : c*a t*δ = c*(a t)^(3/4:ℝ) := by
    have hPow : a t*δ = (a t)^(3/4:ℝ) := by
      change (a t)*(a t)^(-1/4:ℝ) = _
      nth_rw 1 [← rpow_one (a t)]
      rw [← rpow_add (q t).a_pos]
      norm_num
      rfl
    rw [mul_assoc,hPow]
  have hrem := remainder_le_exp_saving (q t) (n t) (d t) (J t) (W t) (w t) (s t)
    hw hδ hδ₁ hp ht.1 hs₀ hs₁ hShift hκ hMargin hStat
  change _ ≤ (n t:ℝ)*weylConstant r*exp (P-c*a t*δ) at hrem
  rw [he] at hrem
  refine hrem.trans ?_
  calc
    _ ≤ (K*(a t)^2)*weylConstant r*exp (P-c*(a t)^(3/4:ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right ht.2 hW.le)
        le_rfl (exp_pos _).le (by positivity)
    _ = exp P*(D*(a t)^2*exp (-c*(a t)^(3/4:ℝ))) := by
      rw [sub_eq_add_neg,exp_add]
      unfold D
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (exp_pos _).le

/-- Both endpoint actions are evaluations of the same mixed curve. -/
def action {r : ℕ} (q : Configuration r) (W w : Fin (r+2) → ℝ) (s t : ℝ) : ℝ :=
  let ξ := interpolatedCountTilt q.a q.b (w 0) t s
  mixedAxisPressure q (w 0) t s + mixedColorPressure q t (fun i ↦ exp (w i)) ξ - s*ξ - ∑ i, W i*w i

@[simp] theorem action_zero {r : ℕ} (q : Configuration r) (W w : Fin (r+2) → ℝ) (s : ℝ) :
    action q W w s 0 = endpointAction q.b q.a W w s := by
  simp only [action,endpointAction,interpolatedCountTilt,mixedAxisPressure,mixedColorPressure,
    sub_zero,one_mul,zero_mul,add_zero]
  ring

@[simp] theorem action_one {r : ℕ} (q : Configuration r) (W w : Fin (r+2) → ℝ) (s : ℝ) :
    action q W w s 1 = endpointAction q.a q.b W w s := by
  simp only [action,endpointAction,interpolatedCountTilt,mixedAxisPressure,mixedColorPressure,
    sub_self,one_mul,zero_mul,zero_add]
  ring

end
end Foulkes.FixedScale.Transition.EmptyEndpoints
