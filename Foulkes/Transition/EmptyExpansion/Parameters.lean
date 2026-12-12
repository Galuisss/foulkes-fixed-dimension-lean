import Foulkes.Transition.EmptyExpansion.MovingDisk
import Foulkes.Transition.Assembly.LongAxis

namespace Foulkes.FixedScale.Transition.EmptyExpansion
open Filter Topology Finset Real CountCurve
noncomputable section
variable {r k : ℕ}
open Spatial EmptySign EmptyCenter EmptyMoments EmptyTaylor EmptyCurve EmptyLocal
open LargeBox (Phases)
open LargeBox.Saddle (chord norm_chord)
variable {q : CaseSequence r} {z : ℕ → Sample r} {κ e : ℝ}
    {w : ℕ → ℝ → Fin (r+2) → ℝ} {s : ℕ → ℝ → ℝ}
    (hr : Assembly.RangeData q) (he : Assembly.Empty q) (H : RealPath q z κ e w s)
    (θ : ℕ → ℝ) (hθ : ∀ n, θ n ∈ Set.Icc (0:ℝ) 1)

open Walls Equiv

include hr H in
theorem fixes_head (σ : cluster z true) : σ.val 0 = 0 := by
  obtain ⟨K,hK,hk⟩ := hr.colors
  obtain ⟨C,hC,hg⟩ := ActiveReal.saddle_geometry r 0 hK
  have hl := hr.color_over_A.const_mul (3*C^2)
  rw [mul_zero] at hl
  refine cluster_fixes_zero_of_separation ?_ σ
  filter_upwards [hk,ActiveReal.eventually_regular hr.large hr.normal hr.small 0,
    hl.eventually_le_const zero_lt_one] with n hk hL h i hi
  have hw := hg (q n) (H.reference n) (hr.normal n) hk (hL _ le_rfl).lower (by simp)
  have hlo := hw.2.2.1
  have hhi := hw.2.2.2.2.1 i hi
  change (q n).aScale ≤ C*(width (z n).z.v 0-1) at hlo
  change width (z n).z.v i ≤ C*colorScale (q n) at hhi
  rw [← mul_div_assoc,div_le_iff₀ (hr.a_scale_pos n),one_mul] at h
  apply le_of_mul_le_mul_left _ hC
  linarith only [h,hlo,mul_le_mul_of_nonneg_left hhi hC.le,hC]

include hr he H hθ in
theorem small_tilt_radius :
    ∃ d > (0:ℝ), ∀ᶠ n in atTop,
      EmptyComplex.tiltBound (w n (θ n)) (κ*((q n).a:ℝ)) ≤
        min (((q n).a:ℝ)^(-d)) (slack (z n).z.v (Fin.succ 0)/4) := by
  obtain ⟨_,_,b,hb,ht⟩ := center_and_tilt q z hr (log_horizon he) H zero_lt_one
    (η:=1/4) (by norm_num)
  refine ⟨b/2,half_pos hb,?_⟩
  filter_upwards [ht,((tendsto_rpow_atTop (half_pos hb)).comp hr.a_large).eventually_ge_atTop 5]
    with n h h5
  refine (h _ (hθ n)).1.trans (min_le_min ?_ (by ring_nf; exact le_rfl))
  refine (mul_le_mul_of_nonneg_right h5 (rpow_nonneg (q n).a_pos.le _)).trans_eq ?_
  dsimp only [Function.comp_apply]
  rw [← rpow_add (q n).a_pos,show b/2 + -b = -(b/2) by ring]

include hr H hθ in
theorem eventual_disk_conditions {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (ht : τ ≤ 1/64) :
    ∀ᶠ n in atTop,
      (∀ i, |w n (θ n) i-(z n).z.v i| ≤ slack (z n).z.v i/4) ∧
      c/(log (q n).a)^2 ≤ 1/16 ∧ ((q n).a:ℝ)^(-τ) ≤ c/(log (q n).a)^2 ∧
      axisSafe (z n) (q n) (w n (θ n)) (s n (θ n)) (((q n).a:ℝ)^τ) := by
  obtain ⟨C,hC,hg⟩ := eventually_referenceGeometry q z hr (Eventually.of_forall H.referenceSample)
  have ha := eventually_axisAdmissible_orbit q z hr hC (mul_pos zero_lt_two H.buffer_pos) ht hg
  have hL := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (tendsto_log_atTop.comp hr.a_large)
  filter_upwards [ha,H.point,near hr H θ hθ (1/4) (by norm_num),hL.eventually_ge_atTop (16*c),
    EmptyComplex.eventually_power_le_logDiskRadius hr.a_large hc hτ] with n ha hp hn hl hδ
  have hn' (i) := (hn i).trans_eq (show _ = slack (z n).z.v i/4 by ring)
  dsimp only [Function.comp_apply] at hl
  exact ⟨hn',(div_le_iff₀ (sq_pos_of_pos (q n).log_a_pos)).mpr (by linarith only [hl]),hδ,
    ha _ (hn' 0) _ (hp _ (hθ n)).count.2.le⟩

include hr in
theorem wall_saving {ε τ : ℝ} (D : ℝ) (h : τ*wallDegree r < ε) :
    Tendsto (fun n => D*((q n).a:ℝ)^(-ε)/(((q n).a:ℝ)^(-τ)/2)^wallDegree r) atTop (𝓝 0) := by
  have ht := ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp hr.a_large).const_mul (D*2^wallDegree r)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards with n
  dsimp only [Function.comp_apply]
  rw [div_pow,← rpow_mul_natCast (q n).a_pos.le,
    show -(ε-τ*wallDegree r) = -ε- -τ*wallDegree r by ring,rpow_sub (q n).a_pos,div_div_eq_mul_div]
  ring

end
end Foulkes.FixedScale.Transition.EmptyExpansion
