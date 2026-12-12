import Foulkes.FixedScale.ShiftDense.Low

namespace Foulkes.FixedScale.ShiftDense
open Finset Filter Topology Real Foulkes.Finite Parts Spatial ShiftSparse
noncomputable section
variable {r : ℕ}

open Route
variable {s : CaseSequence r} {κ C : ℝ} (h : DenseRegime s κ C)
include h

theorem dense_at_top (p : ∀ t, Route (s t)) (g : ∀ t, Room (s t))
    (ht : ∀ t, last (x:=s t) ≤ ((p t).base (g t)).z.countMean) :
    ∃ D c : ℝ, 0 < c ∧ ∀ᶠ t in atTop, Nonempty (DenseEstimate (s t) D c) := by
  let f := fun t => (p t).base (g t)
  let R := fun t => (p t).R (last (x:=s t))
  let A := fun t => headScale (f t) (R t)
  have hw (t) : (s t).m/2 ≤ (f t).w 0 ∧ (f t).w 0 ≤ 2*(s t).m := by
    rw [show (f t).w = _ from (p t).base_w (g t)]
    exact (p t).head_bounds (g t) last_mem
  have hl (t) : (s t).aScale ≤ 2*(r+3:ℝ)*A t ∧ A t ≤ 4*(s t).aScale := by
    unfold A headScale
    rw [show (f t).w = _ from (p t).base_w (g t)]
    exact (p t).head_scale (g t) last_mem
  have hp (t) : 0 < A t := div_pos (((f t).z.weight_pos 0)) ((p t).base_scale (g t)).pos
  have hW : Tendsto (fun t => (f t).w 0) atTop atTop :=
    tendsto_atTop_mono (fun t => (hw t).1) (h.m_large.atTop_div_const (by norm_num))
  have hsmall : Tendsto (fun t => (f t).w 0/((s t).a:ℝ)^2) atTop (𝓝 0) := by
    have hb := h.small.const_mul 2
    rw [mul_zero] at hb
    refine squeeze_zero (fun t => div_nonneg ((f t).z.weight_pos _).le (sq_nonneg _)) ?_ hb
    intro t;rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hw t).2 (sq_nonneg _)
  have hscale : Tendsto (fun t => A t*log (s t).a/(s t).a) atTop (𝓝 0) :=
    h.small_of_le (fun t => (hp t).le) (Eventually.of_forall fun t => (hl t).2)
  have htilt : Tendsto (fun t => log (s t).a/A t) atTop (𝓝 0) := by
    have hb := h.log_over_A.const_mul (2*(r+3:ℝ))
    rw [mul_zero] at hb
    refine squeeze_zero (fun t => div_nonneg (s t).log_a_pos.le (hp t).le) ?_ hb
    intro t
    rw [← mul_div_assoc,div_le_div_iff₀ (hp t) (A_pos (g t).normal)]
    linarith only [mul_le_mul_of_nonneg_left (hl t).1 (s t).log_a_pos.le]
  have hm := h.room_layer (f:=fun t => (s t).a+1) zero_lt_one
    (Eventually.of_forall fun _ => by simp)
  have hc := h.bound
  refine dense_high_count (x:=s) f R (localCountInput r) h.large h.legal
    (Eventually.of_forall fun _ => ⟨rfl,rfl⟩) hW hsmall
    (Eventually.of_forall fun t => (p t).base_scale (g t))
    (by positivity : 0 < (r+3:ℝ)*C) (by norm_num : (0:ℝ) < 4) ?_ hscale ?_ htilt ?_ ?_ ?_
  · filter_upwards [h.hi] with t he
    rw [mul_assoc]
    exact ((p t).scale_bounds (g t) last_mem).2.trans (mul_le_mul_of_nonneg_left he (by positivity))
  · filter_upwards with t
    change (p t).u _ = _
    rw [(p t).tilt_eq last_mem.1,headScale,show (f t).w = _ from (p t).base_w (g t)]
    rfl
  · filter_upwards with t
    simpa only [last,Nat.cast_add,Nat.cast_one] using! ht t
  · filter_upwards with t
    change (s t).a/(s t).aScale ≤ 4*((s t).a/A t)
    rw [← mul_div_assoc,div_le_div_iff₀ (A_pos (g t).normal) (hp t)]
    linarith only [mul_le_mul_of_nonneg_left (hl t).2 (s t).a_pos.le]
  filter_upwards [hm] with t ht
  apply layer_le_targetLayers_of_room _ _ _ ht.1 le_rfl ht.2
  exact ⟨fun _ _ hij => (s t).sorted (Fin.succ_le_succ_iff.mpr hij),fun _ => le_rfl,
    fun i => (s t).sorted (Fin.succ_le_succ_iff.mpr (Fin.castSucc_lt_succ.le)),by simp⟩

theorem dense_estimates :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D c : ℝ, 0 < c ∧
      ∀ᶠ t in atTop, Nonempty (DenseEstimate (s (φ t)) D c) := by
  obtain ⟨φ,hφ,g⟩ := extraction_of_frequently_atTop h.room.frequently
  let p (t) := (g t).route
  by_cases he : ∃ᶠ t in atTop, last (x:=s (φ t)) ≤ ((p t).base (g t)).z.countMean
  · obtain ⟨ψ,hψ,ht⟩ := extraction_of_frequently_atTop he
    exact ⟨φ ∘ ψ,hφ.comp hψ,dense_at_top (h.comp (hφ.comp hψ).tendsto_atTop)
      (fun t => p (ψ t)) (fun t => g (ψ t)) ht⟩
  obtain ⟨ψ,hψ,ht⟩ := extraction_of_frequently_atTop (not_frequently.mp he).frequently
  exact ⟨φ ∘ ψ,hφ.comp hψ,dense_low_count (h.comp (hφ.comp hψ).tendsto_atTop)
    (fun t => p (ψ t)) (fun t => ((p (ψ t)).pick (g (ψ t)) (le_of_not_ge (ht t))).some)⟩
end
end Foulkes.FixedScale.ShiftDense
