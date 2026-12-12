import Foulkes.Transition.ActiveGapReal.Shell
import Foulkes.Transition.ActiveReal.Axis
import Foulkes.Transition.Scales

namespace Foulkes.FixedScale.Transition.ActiveGapReal

open Finset Real Filter Topology Spatial
noncomputable section

variable {r : ℕ}

/-- The same real shell estimate controls the short interval and the
whole width tail. The positive-color count supplies the exponential
in the color scale. -/
theorem centered_tail_absorption {q : Configuration r} {n b : ℕ} {x : Sample r}
    (hx : ActiveReal.Centered q n q.a x) (hab : q.a ≤ b) {C p : ℝ}
    (hC : 0 < C) (hp : 0 < p)
    (hAlo : q.aScale ≤ C*width x.z.v 0) (hAhi : width x.z.v 0 ≤ C*q.aScale)
    (hV : volume x.z.v ≤ C*q.scale)
    (hcol : ∀ i : Fin (r+1), x.z.v i.succ ≤ 2*x.z.v 0)
    (hsmall : exp ((q.a:ℝ)*x.z.v 0) ≤ 1/2)
    (hhead : 2*(-x.z.v 0) ≤ 1-exp x.u)
    (hcount : (n:ℝ)-q.a ≤ p*q.scale/2)
    (hpos : p*q.scale ≤ ActiveReal.positiveMean q.a x.u x.z.v) :
    finitePressure b x.u x.z.v-finitePressure q.a x.u x.z.v ≤
      8*(2:ℝ)^(r+1)*C^2 *
        min (((b-q.a:ℕ):ℝ)*colorScale q) (C*q.scale) *
        exp (-(p/(2*C)*colorScale q))*(1-exp x.u) := by
  let A := width x.z.v 0
  let B := colorScale q
  let τ := -x.z.v 0
  let δ := 1-exp x.u
  let D := p/(2*C)*B
  let s := ActiveReal.axisMean q.a x.u (x.z.v 0)
  have hA : 0 < A := x.z.width_pos 0
  have hA' : 0 < q.aScale := pos_of_mul_pos_left
    ((hA.trans_le hAhi).trans_eq (mul_comm _ _)) hC.le
  have hB : 0 < B := div_pos q.scale_pos hA'
  have hτ : 0 < τ := neg_pos.mpr (x.z.neg 0)
  have hδ : 0 < δ := (mul_pos (by norm_num : (0:ℝ) < 2) hτ).trans_le hhead
  have hsmall' : exp (x.u+((q.a:ℝ)+1)*x.z.v 0) ≤ 1/2 :=
    (exp_le_exp.mpr (by linarith only [x.z.count,x.z.neg 0] :
      x.u+((q.a:ℝ)+1)*x.z.v 0 ≤ (q.a:ℝ)*x.z.v 0)).trans hsmall
  have hm := ActiveReal.mean_eq_positive_add_axis q.a x.u x.z.v
  have hmean : mean (parts (r+2) q.a 2) x.u x.z.v = (n:ℝ) := by
    have h' := hx.mean
    change mean (parts (r+2) x.d 2) x.u x.z.v = _ at h'
    exact (congrArg (fun d : ℕ => mean (parts (r+2) d 2) x.u x.z.v) hx.degree).symm.trans h'
  rw [hmean] at hm
  have hdef : p*q.scale/2 ≤ (q.a:ℝ)-s := by unfold s; linarith only [hm,hcount,hpos]
  have hw := width_lower x.z.neg 0
  have ht : 1/(C*q.aScale) ≤ τ := by
    rw [div_le_iff₀ (mul_pos hC hA')]
    exact hw.trans ((mul_le_mul_of_nonneg_left hAhi hτ.le).trans_eq (by ring))
  have hgap : D ≤ τ*((q.a:ℝ)-s) := by
    have he : D = 1/(C*q.aScale)*(p*q.scale/2) := by unfold D B colorScale; ring
    rw [he]
    exact mul_le_mul ht hdef (div_nonneg (mul_nonneg hp.le q.scale_pos.le) (by norm_num)) hτ.le
  have habsorb := axis_absorbs_tail x.z.count (x.z.neg 0) (a:=q.a) (δ:=δ) rfl
    hsmall' hhead hgap (ActiveReal.axisMean_lower_log x.z.count (x.z.neg 0) q.a_ge_two)
  have hc (i : Fin (r+1)) : x.z.v i.succ < x.z.v 0 := by linarith only [hcol i,x.z.neg 0]
  have htail := tail_budget ((by decide : 1 ≤ 2).trans q.a_ge_two) hab x.z.count
    (x.z.neg 0) hc hsmall habsorb
  have hvol : volume x.z.v/A ≤ C^2*B := by
    have hd : q.aScale/C ≤ A := (div_le_iff₀ hC).2 (by simpa only [mul_comm] using hAlo)
    calc
      _ ≤ (C*q.scale)/(q.aScale/C) :=
        div_le_div₀ (mul_nonneg hC.le q.scale_pos.le) hV (div_pos hA' hC) hd
      _ = _ := by unfold B colorScale; field_simp
  have hcolors := (colorFactor_le_volume (x.z.neg 0) hcol).trans
    (mul_le_mul_of_nonneg_left hvol (by positivity))
  have hmin : min ((b-q.a:ℕ):ℝ) A * B ≤ min (((b-q.a:ℕ):ℝ)*B) (C*q.scale) := by
    refine le_min (mul_le_mul_of_nonneg_right (min_le_left _ _) hB.le) ?_
    exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hAhi) hB.le).trans_eq
      (by unfold B colorScale; field_simp)
  have hm₀ : 0 ≤ min ((b-q.a:ℕ):ℝ) A := le_min (Nat.cast_nonneg _) hA.le
  refine htail.trans ?_
  calc
    _ ≤ 8*min ((b-q.a:ℕ):ℝ) A*((2:ℝ)^(r+1)*(C^2*B))*exp (-D)*δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcolors (by positivity)) (exp_pos _).le) hδ.le
    _ = (8*(2:ℝ)^(r+1)*C^2)*(min ((b-q.a:ℕ):ℝ) A*B)*exp (-D)*δ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmin (by positivity)) (exp_pos _).le) hδ.le

/-- A shell budget at the target point retains at least half the gain
from making the count larger. -/
theorem gain_from_half_budget {q : Configuration r} {n b : ℕ} {x : Sample r}
    (han : q.a ≤ n)
    (hbudget : finitePressure b x.u x.z.v-finitePressure q.a x.u x.z.v ≤
      ((n:ℝ)-q.a)*(1-exp x.u)/2) :
    ((n:ℝ)-q.a)*(1-exp x.u)/2 ≤
      finiteAction q n q.a x.u x.z.v-finiteAction q q.a b x.u x.z.v := by
  rw [same_point_gain]
  have hδ : 1-exp x.u ≤ -x.u := by linarith only [add_one_le_exp x.u]
  have hn : 0 ≤ (n:ℝ)-q.a := sub_nonneg.mpr (Nat.cast_le.mpr han)
  have hh := mul_le_mul_of_nonneg_left hδ hn
  linarith only [hh,hbudget]

/-- The short-width case of the unbounded-color estimate. -/
theorem unbounded_short_gain {q : Configuration r} {b : ℕ} {x : Sample r}
    (hab : q.a ≤ b) {C c : ℝ} (hC : 0 < C)
    (hpressure : finitePressure b x.u x.z.v-finitePressure q.a x.u x.z.v ≤
      C*min (((b-q.a:ℕ):ℝ)*colorScale q) q.scale *
        exp (-c*colorScale q)*(1-exp x.u))
    (hsmall : C*colorScale q*exp (-c*colorScale q) ≤ 1/2) :
    ((b:ℝ)-q.a)*(1-exp x.u)/2 ≤
      finiteAction q b q.a x.u x.z.v-finiteAction q q.a b x.u x.z.v := by
  refine gain_from_half_budget hab (hpressure.trans ?_)
  have hδ : 0 ≤ 1-exp x.u := sub_nonneg.mpr (exp_le_one_iff.mpr x.z.count)
  have hh := mul_le_mul_of_nonneg_right (min_le_left (((b-q.a:ℕ):ℝ)*colorScale q) q.scale)
    (show 0 ≤ C*exp (-c*colorScale q)*(1-exp x.u) by positivity)
  refine hh.trans' (le_of_eq (by ring)) |>.trans ?_
  have he := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ ((b:ℝ)-q.a)*(1-exp x.u) by
    exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab)) hδ)
  rw [Nat.cast_sub hab]
  linarith only [he]

/-- For a distant source the total geometric shell tail is charged to
the count increase of the available target. -/
theorem unbounded_distant_gain {q : Configuration r} {n b : ℕ} {x : Sample r}
    (han : q.a ≤ n) {C c : ℝ}
    (hpressure : finitePressure b x.u x.z.v-finitePressure q.a x.u x.z.v ≤
      C*q.scale*exp (-c*colorScale q)*(1-exp x.u))
    (hbudget : C*q.scale*exp (-c*colorScale q) ≤ ((n:ℝ)-q.a)/2) :
    ((n:ℝ)-q.a)*(1-exp x.u)/2 ≤
      finiteAction q n q.a x.u x.z.v-finiteAction q q.a b x.u x.z.v := by
  have hδ : 0 ≤ 1-exp x.u := sub_nonneg.mpr (exp_le_one_iff.mpr x.z.count)
  exact gain_from_half_budget han (hpressure.trans
    ((mul_le_mul_of_nonneg_right hbudget hδ).trans_eq (by ring)))

theorem eventually_color_budget {B : ℕ → ℝ} (hB : Tendsto B atTop atTop)
    {C c : ℝ} (hc : 0 < c) :
    ∀ᶠ t in atTop, C*B t*exp (-c*B t) ≤ 1/2 := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc).comp hB).const_mul C
  rw [mul_zero] at h
  have he := h.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)
  exact he.mono fun t ht => by
    simpa only [Function.comp_apply,rpow_one,mul_assoc,neg_mul] using ht.le

end
end Foulkes.FixedScale.Transition.ActiveGapReal
