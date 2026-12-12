import Foulkes.FixedScale.ShiftDense.LowGain

namespace Foulkes.FixedScale.ShiftDense
open Finset Filter Topology Real Foulkes.Finite Parts Spatial ShiftSparse
noncomputable section
variable {r : ℕ}

open Route

theorem untilted_bound (x : Configuration r) {d : ℕ} {w : Fin (r+2) → ℝ} {u : ℝ} (z : Saddle d w u) (n : ℝ)
    (hn : |z.countMean-n| ≤ √z.variance) :
    objective (parts (r+2) d 2) 0 w z.v ≤
      objective (parts (r+2) d 2) u w z.v-u*n +
        (8*(-u)*(∑ i,width z.v i) + 2*2^(r+2)*tiltMixedConstant*(-u)^(3/2:ℝ)*volume z.v + 1) := by
  obtain ⟨ξ,rfl⟩ : ∃ ξ, u = -ξ := ⟨-u,(neg_neg u).symm⟩
  have hx := neg_nonpos.mp z.count
  have ht := untilted_objective_le (w:=w) (nonsingleton (r+2) d) z.neg hx (n:=n)
  have he := layerCost_le x ξ n 0 z hx hn
  rw [layerCost,zero_mul,add_zero] at he
  rw [neg_neg,neg_mul,sub_neg_eq_add]
  linarith only [he,ht]

variable {s : CaseSequence r} {κ C : ℝ} (h : DenseRegime s κ C) (p : ∀ t, Route (s t))
    (q : ∀ t, (p t).Pick)

include h in
theorem tilt_decay : Tendsto (fun t => (-(q t).u)^(3/2:ℝ)*(s t).aScale)
    atTop (𝓝 0) := by
  let K := 4*(r+3:ℝ)
  have ht := (h.log_cube_over_A.const_mul (K^3)).sqrt
  rw [mul_zero,sqrt_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun t =>
    mul_nonneg (rpow_nonneg (neg_nonneg.mpr (q t).tilt.2) _) (A_pos (h.normal t)).le) ?_ ht
  filter_upwards [h.room] with t ht
  have hp : 0 ≤ -(q t).u := neg_nonneg.mpr (q t).tilt.2
  have ha := A_pos ht.normal
  have hh : -(q t).u*(s t).aScale ≤ K*log (s t).a := by
    have hh := mul_le_mul_of_nonneg_left ((p t).picked_A (q t) ht).1 hp
    have hd := mul_le_mul_of_nonneg_left ((q t).tilt_mul_width_scale (s t).log_a_pos).2
      (by positivity : 0 ≤ 2*(r+3:ℝ))
    unfold K;linarith only [hh,hd]
  refine le_sqrt_of_sq_le ?_
  rw [mul_pow,← rpow_natCast ((-(q t).u)^(3/2:ℝ)) 2,← rpow_mul hp,
    show (3/2:ℝ)*((2:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast,← mul_div_assoc,
    le_div_iff₀ ha, mul_assoc,← pow_succ,← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hp ha.le) hh _

def axisCost (r : ℕ) := 16*(r+2:ℝ)*widthFactor r

def tailFactor (r : ℕ) (C : ℝ) :=
  2*2^(r+2)*tiltMixedConstant*Saddle.volumeConstant r 1*((r+3:ℝ)*C)

theorem linear_cost {x : Configuration r} (p : Route x) (q : p.Pick) :
    8*(-q.u)*(∑ i,width q.z.v i) ≤ axisCost r * log x.a := by
  have hu : 0 ≤ -q.u := neg_nonneg.mpr q.tilt.2
  have ht := sum_le_sum (s:=univ) fun i _ => (p.widths q).2 i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add r 2,Nat.cast_ofNat] at ht
  have hh := mul_le_mul_of_nonneg_left (q.tilt_mul_width_scale x.log_a_pos).2
    (mul_nonneg (by positivity : (0:ℝ) ≤ r+2) (widthFactor_pos r).le)
  unfold axisCost
  linarith only [hh,mul_le_mul_of_nonneg_left ht hu]

include h in
theorem mixed_cost {g : ℝ} (hg : 0 < g) :
    ∀ᶠ t in atTop, 2*2^(r+2)*tiltMixedConstant*(-(q t).u)^(3/2:ℝ)*volume (q t).z.v ≤
      g*(s t).hScale := by
  have he := (tilt_decay h p q).const_mul (tailFactor r C)
  rw [mul_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds hg),h.room,h.hi] with t he hr ht
  have hv := (q t).z.volume_le (q t).scale_spec (q t).regular.lower (q t).tilt.1
  have hs : (q t).scale ≤ (r+3:ℝ)*(C*(s t).a) :=
    ((p t).scale_bounds hr ((p t).picked_mem (q t))).2.trans
      (mul_le_mul_of_nonneg_left ht (by positivity))
  have hu : 0 ≤ -(q t).u := neg_nonneg.mpr (q t).tilt.2
  have hV := Saddle.volumeConstant_pos r 1
  have hT := tiltMixedConstant_nonneg
  refine (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left hs hV.le))
    (show 0 ≤ 2*2^(r+2)*tiltMixedConstant*(-(q t).u)^(3/2:ℝ) by positivity)).trans ?_
  rw [Configuration.hScale,← mul_div_assoc,le_div_iff₀ (A_pos hr.normal)]
  unfold tailFactor at he
  linarith only [mul_le_mul_of_nonneg_right he (s t).a_pos.le]
end
end Foulkes.FixedScale.ShiftDense
