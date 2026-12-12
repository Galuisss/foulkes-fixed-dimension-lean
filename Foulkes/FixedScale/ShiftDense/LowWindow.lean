import Foulkes.FixedScale.ShiftDense.DenseRegime

namespace Foulkes.FixedScale.ShiftDense
open Finset Filter Topology Real Foulkes.Finite Parts Spatial ShiftSparse
noncomputable section
variable {r : ℕ}

namespace Route
variable {x : Configuration r} (p : Route x) (q : p.Pick)

theorem picked_mem : (q.n:ℝ) ∈ Set.Icc (0:ℝ) ((x.a+1:ℕ):ℝ) :=
  ⟨Nat.cast_nonneg _,(Nat.floor_le q.nonneg).trans q.inside.2⟩

theorem picked_load : shiftedLoads q.rho = p.W q.n := shiftedLoads_lift _ _ _

theorem picked_upper : q.n ≤ x.a+1 := Nat.cast_le.mp (p.picked_mem q).2

theorem picked_strip : Horizontal (rows x) q.rho (x.a+1-q.n) :=
  horizontal_rowLift p.strip p.i ((p.picked_upper q).trans p.cap)

theorem picked_A (h : Room x) : x.aScale ≤ 2*(r+3:ℝ)*q.A ∧ q.A ≤ 4*x.aScale := by
  simp only [RoundedCount.A,p.picked_load q]
  exact p.head_scale h (p.picked_mem q)

def widthFactor (r : ℕ) := 1+Saddle.lowerConstant r 1*2^(r+2)

theorem widthFactor_pos (r : ℕ) : 0 < widthFactor r := by
  have := Saddle.lowerConstant_pos r 1
  unfold widthFactor;positivity

theorem widths : q.A/(2*Saddle.volumeConstant r 1) ≤ width q.z.v 0 ∧
    ∀ i, width q.z.v i ≤ widthFactor r*q.A :=
  width_head_bounds q.z q.scale_spec q.regular.strict.antitone q.regular.lower q.tilt.1

theorem head_pick (h : Room x) : x.m/2 ≤ shiftedLoads q.rho 0 ∧ shiftedLoads q.rho 0 ≤ 2*x.m := by
  rw [p.picked_load q]
  exact p.head_bounds h (p.picked_mem q)

end Route
open Route

def quota (r : ℕ) (κ : ℝ) := min 1 (Saddle.floorConstant r 1*κ/4)
theorem quota_pos (r : ℕ) {κ : ℝ} (h : 0 < κ) : 0 < quota r κ :=
  lt_min zero_lt_one (div_pos (mul_pos (Saddle.floorConstant_pos _ _) h) (by norm_num))

variable {s : CaseSequence r} {κ C : ℝ} (h : DenseRegime s κ C) (p : ∀ t, Route (s t))
    (q : ∀ t, (p t).Pick)

include h in
theorem picked_quota : ∀ᶠ t in atTop, quota r κ*(s t).a ≤ ((q t).n:ℝ) := by
  have hg := h.a_large.const_mul_atTop (quota_pos r h.pos)
  filter_upwards [hg.eventually_ge_atTop 1,h.lo,h.room] with t he ht hr
  have hs : (s t).scale ≤ 2*(q t).scale :=
    ((p t).scale_bounds hr ((p t).picked_mem (q t))).1
  have hu := mul_le_mul_of_nonneg_right (min_le_right 1 (Saddle.floorConstant r 1*κ/4))
    (s t).a_pos.le
  unfold quota at *
  linarith only [he,hu,(q t).count_lower,mul_le_mul_of_nonneg_left (ht.trans hs)
    (Saddle.floorConstant_pos r 1).le]

include h in
theorem picked_width : Tendsto (fun t => width (q t).z.v 0*log (s t).a/((s t).a:ℝ))
    atTop (𝓝 0) := by
  refine h.small_of_le (fun t => ((q t).z.width_pos _).le) (D:=widthFactor r*4) ?_
  filter_upwards [h.room] with t ht
  rw [mul_assoc]
  exact ((p t).widths (q t)).2 0 |>.trans (mul_le_mul_of_nonneg_left
    ((p t).picked_A (q t) ht).2 (widthFactor_pos _).le)

include h in
theorem picked_window_dense :
    Regime (fun t => (q t).sample) 1 ∧ CountWindow (fun t => (q t).sample) true ∧
      ∀ᶠ t in atTop, (q t).sample.w 0 ≤ ((s t).a:ℝ)^2 := by
  have hN := (tendsto_natCast_atTop_iff (R:=ℝ)).mp (tendsto_atTop_mono' atTop (picked_quota h p q)
    (h.a_large.const_mul_atTop (quota_pos _ h.pos)))
  have hW : Tendsto (fun t => shiftedLoads (q t).rho 0) atTop atTop :=
    tendsto_atTop_mono' atTop (h.room.mono fun t ht => ((p t).head_pick (q t) ht).1)
      (h.m_large.atTop_div_const (by norm_num))
  have hr : Regime (fun t => (q t).sample) 1 :=
    ⟨hW.congr fun t => congrFun (q t).sample_w.symm 0,
      Eventually.of_forall fun t => (q t).tilt.1,Eventually.of_forall fun t => (q t).sample.order⟩
  have hnear := rounded_count_near q hN hr
  have hV := Saddle.volumeConstant_pos r 1
  have ha : Tendsto (fun t => width (q t).z.v 0*(-(q t).u)) atTop atTop := by
    refine tendsto_atTop_mono (f:=fun t => log (s t).a/(4*Saddle.volumeConstant r 1)) ?_
      (h.log_large.atTop_div_const (by positivity))
    intro t
    have hx := ((q t).tilt_mul_width_scale (s t).log_a_pos).1
    have hy := mul_le_mul_of_nonneg_left ((div_le_iff₀
      (mul_pos (by norm_num) hV)).mp ((p t).widths (q t)).1) (neg_nonneg.mpr (show (q t).u ≤ 0 from (q t).tilt.2))
    rw [div_le_iff₀ (by positivity)]
    linarith! only [hx,hy]
  have hw := picked_width h p q
  have hb := Saddle.eventually_headRoom (fun t => (q t).z) h.large
    (Saddle.headWidth_div_tendsto (fun t => (q t).z) h.large hw) (2*1)
  have hneg : ∀ᶠ t in atTop, (q t).u < 0 :=
    Eventually.of_forall fun t => (q t).tilt_neg (s t).log_a_pos
  have ht := Saddle.countPole_mul_sqrt_variance_tendsto (fun t => (q t).z)
    zero_lt_one hW ((Eventually.of_forall fun t => (q t).tilt.1).and hneg) ha hb
  refine ⟨hr,⟨fun _ => hneg,fun _ => ht,fun _ => hnear⟩,?_⟩
  filter_upwards [h.room,h.small.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with t ht he
  rw [RoundedCount.sample_w]
  have hu := (div_le_iff₀ (sq_pos_of_pos (s t).a_pos)).mp he
  exact ((p t).head_pick (q t) ht).2.trans (by linarith only [hu])
end
end Foulkes.FixedScale.ShiftDense
