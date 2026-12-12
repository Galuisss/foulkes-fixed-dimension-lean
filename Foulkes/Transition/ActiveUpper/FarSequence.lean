import Foulkes.Transition.ActiveUpper.Far
import Foulkes.Transition.Scales
import Foulkes.FixedScale.ShiftSparse.PowerBounds

namespace Foulkes.FixedScale.Transition.ActiveUpper

open Filter Topology Real Parts Spatial ActiveGapReal

noncomputable section

/-- A count increase of order `R/log a` and a subpolynomial count pole
have a joint gain larger than every fixed logarithmic loss. -/
theorem distant_count_gain_over_log {r : ℕ} (s : CaseSequence r) (n : ℕ → ℕ) (u : ℕ → ℝ)
    (ha : Tendsto (fun t ↦ (s t).a) atTop atTop) (hn : ∀ t, (s t).Normal)
    (hH : UpperBound (fun t ↦ (s t).hScale) (fun t ↦ log (s t).a))
    {c : ℝ} (hc : 0 < c)
    (hCount : ∀ᶠ t in atTop, c*(s t).scale/log (s t).a ≤ (n t:ℝ)-(s t).a)
    (hPole : ∀ᶠ t in atTop, ((s t).a:ℝ)^(-1/4:ℝ) ≤ 1-exp (u t)) :
    Tendsto (fun t ↦ (((n t:ℝ)-(s t).a)*(1-exp (u t))/2)/log (s t).a) atTop atTop := by
  let a (t : ℕ) : ℝ := (s t).a
  have ha' : Tendsto a atTop atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  have hScale := eventually_pow_le_aScale s ha hn hH (ε:=1/4) (by norm_num)
  have hLog := ShiftSparse.log_power_div_power_zero ha' (p:=2) (h:=1/2) (by norm_num)
  apply tendsto_atTop.mpr
  intro K
  let L := max 1 K
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  filter_upwards [hCount,hPole,hScale,hLog.eventually (gt_mem_nhds (show 0 < c/(2*L) by positivity))]
    with t ht hp hs hl
  let l := log (a t)
  let d := (n t:ℝ)-a t
  let g := 1-exp (u t)
  have hl₀ : 0 < l := (s t).log_a_pos
  have ha₀ : 0 < a t := (s t).a_pos
  have hL₁ : K ≤ L := le_max_right _ _
  have hs' : c*(a t)^(3/4:ℝ)/l ≤ d :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num at hs; exact hs.2) hc.le) hl₀.le).trans ht
  have hse : 0 ≤ c*(a t)^(3/4:ℝ)/l := by positivity
  have hmul : c*(a t)^(1/2:ℝ)/l ≤ d*g := by
    have he := mul_le_mul hs' hp (rpow_nonneg ha₀.le _) (hse.trans hs')
    calc
      _ = (c*(a t)^(3/4:ℝ)/l)*(a t)^(-1/4:ℝ) := by
        rw [div_mul_eq_mul_div, mul_assoc,← rpow_add ha₀]
        norm_num
      _ ≤ _ := he
  have he : l^2 ≤ c/(2*L)*(a t)^(1/2:ℝ) := by
    exact (div_le_iff₀ (rpow_pos_of_pos ha₀ (1/2:ℝ))).mp (by
      simpa only [rpow_ofNat] using hl.le)
  have hm : 2*L*l^2 ≤ c*(a t)^(1/2:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*L by positivity)
    convert hh using 1
    field_simp [hL.ne']
  change K ≤ ((d*g)/2)/l
  refine hL₁.trans ((le_div_iff₀ hl₀).mpr ((le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ?_))
  exact (show L*l*2 ≤ c*(a t)^(1/2:ℝ)/l from (le_div_iff₀ hl₀).mpr (by nlinarith only [hm])).trans hmul

/-- A test tilt at exponent one eighth supplies the weaker pole bound
needed to pay the logarithmic prefactors. -/
theorem eventual_pole_ge_of_tilt {a u : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (hu : ∀ᶠ t in atTop, u t ≤ -(a t)^(-1/8:ℝ)) :
    ∀ᶠ t in atTop, (a t)^(-1/4:ℝ) ≤ 1-exp (u t) := by
  have hp := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).comp ha
  filter_upwards [ha.eventually_ge_atTop 1,hp.eventually_ge_atTop 2,hu] with t ha₁ hp₂ ht
  have ha₀ : 0 < a t := zero_lt_one.trans_le ha₁
  let x := (a t)^(-1/8:ℝ)
  have hx : 0 < x := rpow_pos_of_pos ha₀ _
  have hx₁ : x ≤ 1/2 := by
    unfold x
    rw [show (-1/8:ℝ) = -(1/8:ℝ) by ring,rpow_neg ha₀.le,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp₂
  have hsq : x^2 = (a t)^(-1/4:ℝ) := by
    unfold x
    rw [← rpow_natCast ((a t)^(-1/8:ℝ)) 2,← rpow_mul ha₀.le]
    norm_num
  have h := (exp_le_exp.mpr ht).trans (show exp (-x) ≤ (1+x)⁻¹ from by
    rw [exp_neg]
    exact inv_anti₀ (by positivity) (by linarith only [add_one_le_exp x]))
  rw [← hsq]
  have he : x/2 ≤ 1-(1+x)⁻¹ := by
    rw [← one_div,le_sub_iff_add_le,← le_sub_iff_add_le']
    apply (div_le_iff₀ (show 0 < 1+x by positivity)).mpr
    nlinarith only [hx₁,mul_nonneg hx.le (sub_nonneg.mpr hx₁)]
  exact (by nlinarith only [mul_le_mul_of_nonneg_left hx₁ hx.le] : x^2 ≤ x/2).trans
    (he.trans (sub_le_sub_left h _))

/-- Rounding the shortened outer count to a natural number preserves a
fixed fraction of its prescribed increment. -/
theorem eventually_floor_count_gain {r : ℕ} (s : CaseSequence r)
    (ha : Tendsto (fun t ↦ (s t).a) atTop atTop) (hn : ∀ t, (s t).Normal)
    (hH : UpperBound (fun t ↦ (s t).hScale) (fun t ↦ log (s t).a)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in atTop, (η/2)*(s t).scale/log (s t).a ≤ (⌊η*(s t).scale/log (s t).a⌋₊:ℝ) := by
  have ha' := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  have hlog := ShiftSparse.log_div_power_zero ha' (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [eventually_pow_le_aScale s ha hn hH (ε:=1/2) (by norm_num),
    hlog.eventually (gt_mem_nhds (show 0 < η/2 by positivity))] with t hs hl
  let p := η*(s t).scale/log (s t).a
  have hs' : ((s t).a:ℝ)^(1/2:ℝ) ≤ (s t).scale := by norm_num at hs; exact hs.2
  have hp : 2 ≤ p := by
    unfold p
    apply (le_div_iff₀ (s t).log_a_pos).mpr
    have hh := (div_le_iff₀ (rpow_pos_of_pos (s t).a_pos (1/2:ℝ))).mp hl.le
    change log (s t).a ≤ η/2*((s t).a:ℝ)^(1/2:ℝ) at hh
    have he := mul_le_mul_of_nonneg_left hs' hη.le
    linarith only [hh,he]
  have hh := Nat.lt_floor_add_one p
  rw [show η/2*(s t).scale/log (s t).a = p/2 by unfold p; ring]
  linarith only [hp,hh]

/-- The far comparison on a sequence, given the target local estimate
and the whole-width pressure budget. -/
theorem distant_strict_eventually {r : ℕ} (s : CaseSequence r) (n : ℕ → ℕ) (u : ℕ → ℝ)
    (v : ℕ → Fin (r+2) → ℝ)
    (ha : Tendsto (fun t ↦ (s t).a) atTop atTop) (hn : ∀ t, (s t).Normal)
    (hH : UpperBound (fun t ↦ (s t).hScale) (fun t ↦ log (s t).a))
    {c C : ℝ} (hc : 0 < c)
    (hCount : ∀ᶠ t in atTop, c*(s t).scale/log (s t).a ≤ (n t:ℝ)-(s t).a)
    (hPole : ∀ᶠ t in atTop, ((s t).a:ℝ)^(-1/4:ℝ) ≤ 1-exp (u t))
    (hLegal : ∀ᶠ t in atTop, (s t).Legal ∧ (s t).a ≤ n t ∧ n t ≤ (s t).b)
    (hTilt : ∀ᶠ t in atTop, u t ≤ 0 ∧ StrictAnti (v t) ∧ ∀ i, v t i < 0)
    (hTarget : ∀ᶠ t in atTop,
      exp (finiteAction (s t) (n t) (s t).a (u t) (v t)-C*log (s t).a) ≤ (s t).M (n t) (s t).a)
    (hBudget : ∀ᶠ t in atTop, finitePressure (s t).b (u t) (v t)-finitePressure (s t).a (u t) (v t) ≤
      ((n t:ℝ)-(s t).a)*(1-exp (u t))/2) :
    ∀ᶠ t in atTop, (s t).sourceMultiplicity < (s t).targetMultiplicity := by
  have hG := distant_count_gain_over_log s n u ha hn hH hc hCount hPole
  have hLog := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha)
  filter_upwards [hG.eventually_gt_atTop (upperLogConstant r+C),hLog.eventually_ge_atTop 1,
    hLegal,hTilt,hTarget,hBudget] with t hg hl hq ht hDown hb
  exact strict_of_half_budget (s t) hq.1 hq.2.1 hq.2.2 ht.1 ht.2.2 ht.2.1.antitone hl hDown hb
    ((lt_div_iff₀ (s t).log_a_pos).mp hg)

end
end Foulkes.FixedScale.Transition.ActiveUpper
