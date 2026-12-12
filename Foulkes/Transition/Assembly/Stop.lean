import Foulkes.Transition.Assembly.LongAxis

namespace Foulkes.FixedScale.Transition.Assembly
open Finset Filter Topology Real Spatial ActiveReal ActiveGapReal
noncomputable section
variable {r : ℕ} {q : CaseSequence r} {n : ℕ → ℕ} {s : ℕ → Sample r} {M : ℝ}

/-- Truncating by one head width keeps the axis gain and the missing
degree tail on comparable scales for all diverging color scales. -/
def stop (x : Configuration r) := min x.b (x.a+⌊x.aScale⌋₊)

theorem stop_mem (x : Configuration r) : x.a ≤ stop x ∧ stop x ≤ x.b :=
  ⟨le_min x.a_le_b (Nat.le_add_right _ _),min_le_left _ _⟩

theorem stop_le (x : Configuration r) (hx : x.Normal) :
    (stop x:ℝ)-x.a ≤ x.aScale := by
  rw [sub_le_iff_le_add',stop]
  exact (Nat.cast_le.mpr (min_le_right _ _)).trans (by
    rw [Nat.cast_add]
    exact add_le_add le_rfl (Nat.floor_le (div_pos (x.a_pos.trans hx.1) x.scale_pos).le))

theorem head_increase (h : RangeData q) (K : ℝ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t in atTop, K*(q t).aScale ≤ ε*(q t).a := by
  filter_upwards [h.H_large.eventually_ge_atTop (K/ε)] with t ht
  have hh := (div_le_div_iff₀ he (h.a_scale_pos t)).mp ht
  exact hh.trans_eq (mul_comm _ _)

theorem stop_tests (h : RangeData q) (ha : Active q) : UpperTests q (fun t => stop (q t)) := by
  apply ha.tests h
  intro ε he
  filter_upwards [head_increase h 1 ε he] with t ht
  linarith only [ht,stop_le (q t) (h.normal t)]

theorem stop_far (h : RangeData q) :
    ∀ᶠ t in atTop, (Near (q t) → stop (q t) = (q t).b) ∧
      (¬ Near (q t) → ((q t).a:ℝ)^(1/16:ℝ) ≤ (stop (q t):ℝ)-(q t).a) := by
  have hl := (tendsto_rpow_atTop (show (0:ℝ)<1/2-1/16 by norm_num)).comp h.a_large
  filter_upwards [hl.eventually_ge_atTop 2,h.A_lower,h.A_large.eventually_ge_atTop 2]
    with t ht ha hA
  let x := q t
  have hu : (x.a:ℝ)^(1/16:ℝ) ≤ (⌊x.aScale⌋₊:ℝ) := by
    change 2 ≤ (x.a:ℝ)^(1/2-1/16:ℝ) at ht
    rw [rpow_sub x.a_pos,le_div_iff₀ (rpow_pos_of_pos x.a_pos _)] at ht
    change _ ≤ x.aScale at ha
    change 2 ≤ x.aScale at hA
    linarith only [ht,ha,hA,Nat.lt_floor_add_one x.aScale]
  constructor
  · intro hn
    have h₀ : x.b-x.a ≤ ⌊x.aScale⌋₊ := Nat.cast_le.mp (le_trans hn hu)
    exact min_eq_left (by change x.b ≤ x.a+⌊x.aScale⌋₊; omega)
  intro hn
  change (x.a:ℝ)^(1/16:ℝ) ≤ ((min x.b (x.a+⌊x.aScale⌋₊):ℕ):ℝ)-x.a
  have hh := le_of_not_ge (show ¬ (((x.b-x.a:ℕ):ℝ) ≤ (x.a:ℝ)^(1/16:ℝ)) from hn)

  rw [Nat.cast_sub x.a_le_b] at hh
  rw [Nat.cast_min,Nat.cast_add,← min_sub_sub_right,add_sub_cancel_left]
  exact le_min hh hu

theorem budget_stop {x : Configuration r} {C D c : ℝ} (hx : x.Normal)
    (hC : 0 < C) (hD : 0 < D) (hA : 2 ≤ x.aScale)
    (hfast : 2*C*(1+D)*colorScale x*exp (-c*colorScale x) ≤ 1/2) :
    C*min (((x.b-x.a:ℕ):ℝ)*colorScale x) (D*x.scale)*exp (-c*colorScale x) ≤
      ((stop x:ℝ)-x.a)/2 := by
  have ha : 0 < x.aScale := div_pos (x.a_pos.trans hx.1) x.scale_pos
  have hb := zero_lt_one.trans_le (one_le_colorScale hx)
  have hs : x.scale = colorScale x*x.aScale := (div_mul_cancel₀ _ ha.ne').symm
  let E := exp (-c*colorScale x)
  have hp : 0 < E := exp_pos _
  rw [stop,Nat.cast_min,Nat.cast_add,← min_sub_sub_right,add_sub_cancel_left,← min_div_div_right
    (by norm_num : (0:ℝ) ≤ 2)]
  apply le_min
  · have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (min_le_left (((x.b-x.a:ℕ):ℝ)*colorScale x) (D*x.scale)) hC.le) hp.le
    have hg : (0:ℝ) ≤ (x.b:ℝ)-x.a := sub_nonneg.mpr (Nat.cast_le.mpr x.a_le_b)
    rw [Nat.cast_sub x.a_le_b] at hu ⊢
    have ht := mul_le_mul_of_nonneg_right hfast hg
    have hm := mul_nonneg (mul_nonneg (mul_nonneg hC.le hb.le) hp.le) hg
    unfold E at *
    linarith only [ht,hu,hm,mul_nonneg hD.le hm]
  have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (min_le_right (((x.b-x.a:ℕ):ℝ)*colorScale x) (D*x.scale)) hC.le) hp.le
  have ht := mul_le_mul_of_nonneg_right hfast ha.le
  have hm := mul_nonneg (mul_nonneg (mul_nonneg hC.le hb.le) hp.le) ha.le
  refine hu.trans ?_
  rw [hs]
  unfold E at *
  linarith only [ht,hm,hA,Nat.lt_floor_add_one x.aScale]

theorem stop_gain (h : RangeData q) (y : Target q (fun t => stop (q t)) s M)
    (hB : Tendsto (fun t => colorScale (q t)) atTop atTop) :
    Gain q (fun t => stop (q t)) s := by
  obtain ⟨C,p,hC,hp,hg⟩ := y.geometry h
  let K := 8*(2:ℝ)^(r+1)*C^2
  have hk : 0 < K := by unfold K; positivity
  have hc : 0 < p/(2*C) := by positivity
  have hbud := eventually_color_budget (C:=2*K*(1+C)) hB hc
  have hcnt : ∀ᶠ t in atTop, (stop (q t):ℝ)-(q t).a ≤ p*(q t).scale/2 := by
    filter_upwards [hB.eventually_ge_atTop (2/p)] with t ht
    have he := (div_le_div_iff₀ hp (h.a_scale_pos t)).mp ht
    exact (stop_le _ (h.normal t)).trans (by linarith only [he])
  refine ⟨1/2,by norm_num,?_⟩
  filter_upwards [y.hits,hg,y.axis_control h hC hg,hcnt,hbud,stop_far h,
    y.pole (1/64) (by norm_num),h.A_large.eventually_ge_atTop 2]
    with t ht hg ha hn hb hf hu hA
  refine ⟨s t,fun hh => ⟨hf.1 hh,rfl⟩,?_⟩
  have hv := hg.head.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hC.le)
  have he := centered_tail_absorption ht (q t).a_le_b hC hp hv hg.width hg.volume
    ha.1 ha.2.1 ha.2.2 hn hg.colored
  have hd := sub_nonneg.mpr (exp_le_one_iff.mpr (s t).z.count)
  have hw := mul_le_mul_of_nonneg_right (budget_stop (h.normal t) hk hC hA hb) hd
  rw [div_mul_eq_mul_div,neg_mul] at hw
  have hn := (stop_mem (q t)).1
  refine le_trans ?_ (gain_from_half_budget hn (x:=s t) (he.trans hw))
  rw [neg_div]
  exact (mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2)
    (sub_nonneg.mpr (Nat.cast_le.mpr hn)))).trans_eq (by ring)

theorem active_unbounded (h : RangeData q) (ha : Active q)
    (hB : Tendsto (fun t => colorScale (q t)) atTop atTop) : Strict q := by
  obtain ⟨_,_,y⟩ := select_target h (stop_tests h ha)
    (Eventually.of_forall fun t => stop_mem (q t))
  exact strict_of_gain h y (stop_gain h y hB) ((stop_far h).mono fun _ ht => ht.2)

end
end Foulkes.FixedScale.Transition.Assembly
