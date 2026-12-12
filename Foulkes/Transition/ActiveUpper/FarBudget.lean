import Foulkes.Transition.ActiveUpper.FarSequence
import Foulkes.Transition.ActiveGapReal.Unbounded

namespace Foulkes.FixedScale.Transition.ActiveUpper

open Finset Filter Topology Real Parts Spatial ActiveGapReal

noncomputable section

/-- At a logarithmically growing color scale the whole-width shell cost
is negligible even for a count increase shortened by a logarithm. -/
theorem tail_decay_over_log {a B : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (ha₀ : ∀ t, 0 < a t) (ha₁ : ∀ t, 0 ≤ log (a t)) {c g : ℝ} (hc : 0 < c) (hg : 0 < g)
    (hB : ∀ᶠ t in atTop, g*log (a t) ≤ B t) :
    Tendsto (fun t ↦ exp (-c*B t)*log (a t)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (ShiftSparse.log_div_power_zero ha (mul_pos hc hg))
  · exact Eventually.of_forall fun t ↦ mul_nonneg (exp_pos _).le (ha₁ t)
  · filter_upwards [hB] with t ht
    have he : exp (-c*B t) ≤ ((a t)^(c*g))⁻¹ := by
      rw [← rpow_neg (ha₀ t).le, rpow_def_of_pos (ha₀ t)]
      exact exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left ht hc.le])
    rw [div_eq_mul_inv,mul_comm (log (a t))]
    exact mul_le_mul_of_nonneg_right he (ha₁ t)

/-- Whole-width pressure budget obtained from the exact centered shell
bound and logarithmically many long-coordinate steps. -/
theorem eventually_whole_budget {r : ℕ} (q : CaseSequence r) (n : ℕ → ℕ) (s : ℕ → Sample r)
    (ha : Tendsto (fun t ↦ (q t).a) atTop atTop)
    {C p c g : ℝ} (hC : 0 < C) (hp : 0 < p) (hc : 0 < c) (hg : 0 < g)
    (hColor : ∀ᶠ t in atTop, g*log (q t).a ≤ colorScale (q t))
    (hCount : ∀ᶠ t in atTop, c*(q t).scale/log (q t).a ≤ (n t:ℝ)-(q t).a)
    (hGeom : ∀ᶠ t in atTop,
      ActiveReal.Centered (q t) (n t) (q t).a (s t) ∧
      (q t).aScale ≤ C*width (s t).z.v 0 ∧ width (s t).z.v 0 ≤ C*(q t).aScale ∧
      volume (s t).z.v ≤ C*(q t).scale ∧
      (∀ i : Fin (r+1), (s t).z.v i.succ ≤ 2*(s t).z.v 0) ∧
      exp ((q t).a*(s t).z.v 0) ≤ 1/2 ∧ 2*(-(s t).z.v 0) ≤ 1-exp (s t).u ∧
      (n t:ℝ)-(q t).a ≤ p*(q t).scale/2 ∧
      p*(q t).scale ≤ ActiveReal.positiveMean (q t).a (s t).u (s t).z.v) :
    ∀ᶠ t in atTop, finitePressure (q t).b (s t).u (s t).z.v-finitePressure (q t).a (s t).u (s t).z.v
      ≤ ((n t:ℝ)-(q t).a)*(1-exp (s t).u)/2 := by
  let D := 8*(2:ℝ)^(r+1)*C^3
  let A := p/(2*C)
  have hD : 0 < D := by unfold D; positivity
  have hA : 0 < A := by unfold A; positivity
  have ha' : Tendsto (fun t ↦ ((q t).a:ℝ)) atTop atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  have hDecay := (tail_decay_over_log ha' (fun t ↦ (q t).a_pos) (fun t ↦ (q t).log_a_pos.le) hA hg hColor).const_mul D
  rw [mul_zero] at hDecay
  filter_upwards [hGeom,hCount,hDecay.eventually (gt_mem_nhds (show 0 < c/2 by positivity))] with t hm hn hSmall
  obtain ⟨hcenter,hAlo,hAhi,hV,hcol,hsmall,hhead,hcount,hpos⟩ := hm
  let x := q t
  let Δ := 1-exp (s t).u
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr (exp_le_one_iff.mpr (s t).z.count)
  have he := centered_tail_absorption hcenter x.a_le_b hC hp hAlo hAhi hV hcol hsmall hhead hcount hpos
  have hTail : finitePressure x.b (s t).u (s t).z.v-finitePressure x.a (s t).u (s t).z.v ≤
      D*x.scale*exp (-A*colorScale x)*Δ := by
    refine he.trans ?_
    have h := mul_le_mul_of_nonneg_left (min_le_right ((((x.b-x.a:ℕ):ℝ))*colorScale x) (C*x.scale))
      (show 0 ≤ 8*(2:ℝ)^(r+1)*C^2 by positivity)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (exp_pos _).le) hΔ).trans_eq ?_
    unfold D A x
    ring
  refine hTail.trans ?_
  have hR : D*exp (-A*colorScale x)*log x.a ≤ c/2 := by
    simpa only [mul_assoc] using hSmall.le
  have hR' := (le_div_iff₀ x.log_a_pos).mpr hR
  have h := mul_le_mul_of_nonneg_right hR' x.scale_pos.le
  have hn' : c/2*x.scale/log x.a ≤ ((n t:ℝ)-x.a)/2 := by
    calc
      _ = (c*x.scale/log x.a)*(1/2) := by ring
      _ ≤ ((n t:ℝ)-x.a)*(1/2) := mul_le_mul_of_nonneg_right hn (by norm_num)
      _ = _ := by ring
  calc
    _ = (D*exp (-A*colorScale x)*x.scale)*Δ := by ring
    _ ≤ (c/2*x.scale/log x.a)*Δ := mul_le_mul_of_nonneg_right (h.trans_eq (by ring)) hΔ
    _ ≤ ((n t:ℝ)-x.a)*Δ/2 := (mul_le_mul_of_nonneg_right hn' hΔ).trans_eq (by ring)

end
end Foulkes.FixedScale.Transition.ActiveUpper
