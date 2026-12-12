import Foulkes.Transition.Assembly.Target
import Foulkes.Transition.ActiveLocal.Applications

namespace Foulkes.FixedScale.Transition.Assembly
open Finset Filter Topology Real Spatial ActiveReal ActiveGapReal
noncomputable section
variable {r : ℕ} {q : CaseSequence r} {n : ℕ → ℕ} {s : ℕ → Sample r} {M : ℝ}

open ActiveUpper ActiveLocal

theorem Target.lower (h : RangeData q) (y : Target q n s M) :
    ∀ᶠ t in atTop, exp (finiteAction (q t) (n t) (q t).a (s t).u (s t).z.v -
      lossDegree r*log (q t).a) ≤ (q t).M (n t) (q t).a := by
  obtain ⟨hc,hd⟩ := y.window h
  refine eventually_exp_finiteAction_le_M_centered q n (y.regime h) hc hd h.large h.normal
    h.colors h.scale h.horizon ?_ ?_ (y.polynomial h)
  · simpa only [neg_div] using y.pole (1/64) (by norm_num)
  filter_upwards [Configuration.legal_eventually h.small,y.size,y.hits] with t ht hs he
  exact ⟨ht,hs.1,he⟩

theorem power_save (h : RangeData q) {c : ℝ} (hc : 0 < c) (K : ℝ) :
    ∀ᶠ t in atTop, K*log (q t).a <
      c*(((q t).a:ℝ)^(1/16:ℝ))*((q t).a:ℝ)^(-1/64:ℝ) := by
  have ht := (ShiftSparse.log_div_power_zero h.a_large (show (0:ℝ) < 1/16+ -1/64
    by norm_num)).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hc)] with t ht
  rw [mul_assoc c,← rpow_add (q t).a_pos,← div_lt_iff₀ (rpow_pos_of_pos (q t).a_pos _),
    mul_div_assoc]
  exact ht

theorem pole_save (h : RangeData q) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t in atTop, ((q t).a:ℝ)^(-1/6:ℝ) ≤ c*((q t).a:ℝ)^(-1/64:ℝ) := by
  have ht := ((tendsto_rpow_atTop (show (0:ℝ)<1/6-1/64 by norm_num)).comp h.a_large).eventually_ge_atTop c⁻¹
  filter_upwards [ht] with t ht
  change c⁻¹ ≤ ((q t).a:ℝ)^(1/6-1/64:ℝ) at ht
  have hh := mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hc).mp ht)
    (rpow_nonneg (q t).a_pos.le (-1/6:ℝ))
  rw [one_mul,mul_assoc,mul_left_comm _ c,← rpow_add (q t).a_pos,show (1/6-1/64+ -1/6:ℝ) = -1/64 by norm_num] at hh
  exact hh

def Gain (q : CaseSequence r) (n : ℕ → ℕ) (s : ℕ → Sample r) :=
  ∃ c > (0:ℝ), ∀ᶠ t in atTop, ∃ z : Sample r,
    (Near (q t) → n t = (q t).b ∧ z = s t) ∧
    c*((n t:ℝ)-(q t).a)*((q t).a:ℝ)^(-1/64:ℝ) ≤
      finiteAction (q t) (n t) (q t).a (s t).u (s t).z.v -
      finiteAction (q t) (q t).a (q t).b z.u z.z.v

theorem Gain.comp (h : Gain q n s) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Gain (q ∘ φ) (n ∘ φ) (s ∘ φ) := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c,hc,hφ.eventually he⟩

theorem near_strict (h : RangeData q) (y : Target q n s M) (hg : Gain q n s)
    (hn : ∀ᶠ t in atTop, Near (q t)) : Strict q := by
  obtain ⟨c,hc,he⟩ := hg
  obtain ⟨hw,hd⟩ := y.window h
  refine eventually_strict_near_diagonal_centered q (y.regime h) hw hd h.large h.normal
    h.colors h.scale h.horizon ?_ ?_ hn ?_
  · simpa only [neg_div] using y.pole (1/64) (by norm_num)
  · filter_upwards [y.hits,Configuration.legal_eventually h.small,he,hn] with t ht hl he hn
    obtain ⟨_,hz,_⟩ := he
    exact ⟨hl,(hz hn).1 ▸ ht⟩
  filter_upwards [pole_save h hc,he,hn] with t ht he hn
  obtain ⟨z,hz,he⟩ := he
  rw [(hz hn).1,(hz hn).2] at he
  have hh : (1:ℝ) ≤ (q t).b-((q t).a:ℝ) := by
    rw [le_sub_iff_add_le',← Nat.cast_one (R:=ℝ),← Nat.cast_add]
    exact Nat.cast_le.mpr (h.normal t).2.2.1
  exact ht.trans ((mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le hh)
    (rpow_nonneg (q t).a_pos.le _)).trans he)

theorem far_strict (h : RangeData q) (y : Target q n s M) (hg : Gain q n s)
    (hn : ∀ᶠ t in atTop, ((q t).a:ℝ)^(1/16:ℝ) ≤ (n t:ℝ)-(q t).a) :
    Strict q := by
  obtain ⟨c,hc,he⟩ := hg
  filter_upwards [Configuration.legal_eventually h.small,y.size,y.lower h,he,hn,
    power_save h hc (upperLogConstant r+lossDegree r),
    (tendsto_log_atTop.comp h.a_large).eventually_ge_atTop 1] with t hl hs hm he hn hp hh
  obtain ⟨z,_,hg⟩ := he
  have hub := M_le_exp_finiteAction (q t) hl le_rfl (q t).a_le_b z.z.count z.z.neg z.z.strict.antitone
  rw [Configuration.M_source] at hub
  refine lt_of_le_of_lt hub (lt_of_lt_of_le (exp_lt_exp.mpr ?_)
    (hm.trans (((q t).M_mono hl hs.1 hs.2).trans_eq (q t).M_target)))
  have ht := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hc.le)
    (rpow_nonneg (q t).a_pos.le (-1/64:ℝ))).trans hg
  linarith only [ht,hp,upperCost_le_log (q t) hh]

theorem strict_of_gain (h : RangeData q) (y : Target q n s M) (hg : Gain q n s)
    (hn : ∀ᶠ t in atTop, ¬ Near (q t) → ((q t).a:ℝ)^(1/16:ℝ) ≤ (n t:ℝ)-(q t).a) :
    Strict q := by
  unfold Strict
  apply eventually_of_subseq
  intro φ hφ
  by_cases he : ∀ᶠ t in atTop, Near (q (φ t))
  · have ht := hφ.tendsto_atTop
    exact ⟨id,strictMono_id,near_strict (h.comp ht) (y.comp ht) (hg.comp ht) he⟩
  obtain ⟨ψ,hψ,hh⟩ := extraction_of_frequently_atTop (not_eventually.mp he)
  have ht := (hφ.comp hψ).tendsto_atTop
  exact ⟨ψ,hψ,far_strict (h.comp ht) (y.comp ht) (hg.comp ht)
    ((ht.eventually hn).mono fun t he => he (hh t))⟩
end
end Foulkes.FixedScale.Transition.Assembly
