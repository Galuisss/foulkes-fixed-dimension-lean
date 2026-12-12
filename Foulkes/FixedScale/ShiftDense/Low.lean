import Foulkes.FixedScale.ShiftDense.LowLoss
import Foulkes.Parts.TranslationLayerLower

namespace Foulkes.FixedScale.ShiftDense
open Finset Filter Topology Real Foulkes.Finite Parts Spatial ShiftSparse
noncomputable section
variable {r : ℕ}

open Route
variable {s : CaseSequence r} {κ C : ℝ} (h : DenseRegime s κ C) (p : ∀ t, Route (s t))
    (q : ∀ t, (p t).Pick)

def shellCost (r : ℕ) := log (2^(r+3)*(r+2).factorial)+2*(r+3:ℝ)+1

include h in
theorem low_upper :
    ∀ᶠ t in atTop, ∀ j, (s t).a ≤ j → j < min (s t).b (s t).second →
      sourceShells (s t) j ≤
      exp (objective (parts (r+2) (s t).a 2) (q t).u (shiftedLoads (q t).rho) (q t).z.v -
        (q t).u*(q t).n+(axisCost r+1+shellCost r)*log (s t).a -
        (saving r κ/2)*(s t).hScale) := by
  let K := log ((2:ℝ)^(r+3)) + 2*(r+2:ℝ)+1
  have ht := (picked_width h p q).const_mul K
  rw [mul_zero] at ht
  have hn := (picked_window_dense h p q).2.1.near rfl
  filter_upwards [h.legal,h.log_large.eventually_ge_atTop 1,picked_gain h p q,
    mixed_cost h p q (half_pos (saving_pos r h.pos)),ht.eventually (ge_mem_nhds zero_lt_one),
    hn.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with t hx ha hg hm hu hn j hj hj'
  rw [← mul_div_assoc,div_le_one (s t).a_pos,← mul_assoc] at hu
  obtain ⟨he,hcut⟩ := shell_cutoff_small _ hx (q t).z.neg ha hu
  have hjm := lt_of_lt_of_le hj' (min_le_right _ _)
  obtain ⟨σ,hσ,hmax⟩ := exists_max_shell _ hx _ hj hjm
  refine (shell_at_point _ _ _ _ hj hjm hσ hmax (q t).z.neg
    (fun _ => (q t).z.strict.antitone (Fin.zero_le _)) he).trans (exp_le_exp.mpr ?_)
  have hl := shellLoss_le _ j hx _ ha hcut
  have hn' : |(q t).z.countMean-(q t).n| ≤ √(q t).z.variance := by
    change ((q t).z.countMean-(q t).n)/√(q t).z.variance ∈ Metric.ball (0:ℝ) 1 at hn
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_div,abs_of_pos (sqrt_pos.mpr (q t).z.variance_pos),
      div_lt_one (sqrt_pos.mpr (q t).z.variance_pos)] at hn
    exact hn.le
  have hb := untilted_bound (s t) (q t).z _ hn'
  change objective _ _ (shiftedLoads (q t).rho) (q t).z.v ≤
    objective _ (q t).u (shiftedLoads (q t).rho) (q t).z.v - (q t).u * (q t).n +
      (8*(-(q t).u)*(∑ i,width (q t).z.v i) +
        2*2^(r+2)*tiltMixedConstant*(-(q t).u)^(3/2:ℝ)*volume (q t).z.v + 1) at hb
  unfold shellCost
  linarith only [hg j σ hj hσ,hl,hb,hm,linear_cost (p t) (q t),ha]

include h p q in
theorem dense_low_count :
    ∃ D c : ℝ, 0 < c ∧ ∀ᶠ t in atTop, Nonempty (DenseEstimate (s t) D c) := by
  obtain ⟨hr,hc,hw⟩ := picked_window_dense h p q
  obtain ⟨K,hk⟩ := localCountInput r s (fun t => (q t).rho) (fun t => (q t).sample) 1
    (Eventually.of_forall fun _ => ⟨rfl,rfl⟩) h.large hr hc (picked_width h p q) hw
  let D := max K (axisCost r+1+shellCost r)
  refine ⟨D,saving r κ/2,half_pos (saving_pos r h.pos),?_⟩
  filter_upwards [hk,low_upper h p q,h.room_layer (quota_pos r h.pos) (picked_quota h p q)]
    with t hL hU hroom
  let E := objective (parts (r+2) (s t).a 2) (q t).u (shiftedLoads (q t).rho) (q t).z.v -
    (q t).u*(q t).n
  have hr := layer_le_targetLayers_of_room (s t) (s t).a (q t).n hroom.1
    ((p t).picked_upper (q t)) hroom.2 ((p t).picked_strip (q t))
  refine ⟨⟨E,?_,fun j hj hj' => (hU _ hj hj').trans (exp_le_exp.mpr ?_)⟩⟩
  · rw [(q t).sample_w] at hL
    exact le_trans (exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (s t).log_a_pos.le) E)) (hL.trans hr)
  exact sub_le_sub_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) (s t).log_a_pos.le)) _
end
end Foulkes.FixedScale.ShiftDense
