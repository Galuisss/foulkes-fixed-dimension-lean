import Foulkes.Transition.ActiveReal.Axis
import Foulkes.Transition.ActiveReal.Geometry

namespace Foulkes.FixedScale.Transition.ActiveReal

open Filter Topology Real Spatial

noncomputable section

variable {r : ℕ}

/-- Test the exact truncated axis at a power-sized distance from the
count pole. The two missing atoms are absorbed in the initial radius. -/
theorem eventually_axis_test (s : CaseSequence r)
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (hn : ∀ t, (s t).Normal)
    (hH : UpperBound (fun t => (s t).hScale) (fun t => log (s t).a))
    (hlarge : Tendsto (fun t => (s t).hScale) atTop atTop)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hε' : ε < 1/2) :
    ∀ᶠ t in atTop, ∀ d ≥ (s t).a, ∀ v : Fin (r+2) → ℝ, (∀ i, v i < 0) →
      (s t).aScale ≤ C*(width v 0-1) → width v 0 ≤ C*(s t).aScale →
      ε/(2*C)*(s t).aScale*log (s t).a ≤ axisMean d (-((s t).a:ℝ)^(-ε)) (v 0) := by
  have ha' : Tendsto (fun t => ((s t).a:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ha
  have hpow : Tendsto (fun t => ((s t).a:ℝ)^(1/2-ε)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hε')).comp ha'
  filter_upwards [(eventually_pow_le_aScale s ha hn hH (ε:=1/2) (by norm_num)),
    hlarge.eventually_ge_atTop (C*log 2),hpow.eventually_ge_atTop (2*C),
    (tendsto_log_atTop.comp ha').eventually_ge_atTop (2*log 4/ε)] with t hAs hH₀ hp hlog
  intro d hd v hv hAl hAu
  let q := s t
  let A := q.aScale
  let P := (q.a:ℝ)^(-ε)
  have hA : 0 < A := div_pos (q.normal_m_pos (hn t)) q.scale_pos
  have hP : 0 < P := rpow_pos_of_pos q.a_pos _
  have hz : 0 < -v 0 := neg_pos.mpr (hv 0)
  have hshort : (-v 0)*A ≤ C := by
    have h := mul_le_mul_of_nonneg_left hAl hz.le
    linarith only [h,mul_le_mul_of_nonneg_left (width_upper hv 0) hC.le]
  have hlong : 1 ≤ (-v 0)*(C*A) :=
    (width_lower hv 0).trans (mul_le_mul_of_nonneg_left hAu hz.le)
  have hSmall : 2*C ≤ P*A := by
    refine hp.trans ?_
    change (q.a:ℝ)^(1/2-ε) ≤ P*A
    rw [sub_eq_add_neg,rpow_add q.a_pos,mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa only [show 1-(1/2:ℝ) = 1/2 by norm_num] using hAs.1) hP.le
  have hδ : 1-exp (-P+2*v 0) ≤ 2*P := by
    have h := mul_le_mul_of_nonneg_left hshort (by norm_num : 0 ≤ (2:ℝ))
    have h' : 2*(-v 0) ≤ P := le_of_mul_le_mul_right (by linarith only [h,hSmall]) hA
    linarith only [add_one_le_exp (-P+2*v 0),h']
  have hH₁ : q.aScale*log 2 ≤ ((q.a:ℝ)/C) := by
    change C*log 2 ≤ (q.a:ℝ)/A at hH₀
    have he := (le_div_iff₀ hA).mp hH₀
    exact (le_div_iff₀ hC).mpr (by linarith only [he])
  have hlower : log 2 ≤ (-v 0)*(q.a:ℝ) := by
    have he := mul_le_mul_of_nonneg_left ((le_div_iff₀ hC).mp hH₁) hz.le
    have hLog : 0 ≤ log 2 := log_nonneg (by norm_num)
    linarith only [he,mul_le_mul_of_nonneg_right hlong hLog]
  have hd' : (q.a:ℝ) ≤ d := by exact_mod_cast hd
  have hN : 1/2 ≤ 1-exp (-P+((d:ℝ)+1)*v 0) := by
    have hx : -P+((d:ℝ)+1)*v 0 ≤ -log 2 := by
      have he := mul_le_mul_of_nonneg_left (show (q.a:ℝ) ≤ d+1 by linarith only [hd']) hz.le
      linarith only [he,hlower,hP]
    have h := exp_le_exp.mpr hx
    rw [exp_neg,exp_log (by norm_num : 0 < (2:ℝ))] at h
    linarith
  have h₁ := log_le_log (by norm_num : (0:ℝ) < 1/2) hN
  have h₂ := log_le_log (sub_pos.mpr (exp_lt_one_iff.mpr (show -P+2*v 0 < 0 by linarith))) hδ
  have hL := axisMean_lower_log (u:=-P) (neg_nonpos.mpr hP.le) (hv 0) (q.a_ge_two.trans hd)
  rw [log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),log_one] at h₁
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) hP.ne',show log P = -ε*log q.a by
    unfold P
    rw [log_rpow q.a_pos,mul_comm]] at h₂
  have h4 : log 4 = 2*log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
  have hlog' : 2*log 4 ≤ log (q.a:ℝ)*ε := (div_le_iff₀ hε).mp hlog
  have hlast : (ε/2)*log q.a ≤ (-v 0)*axisMean d (-P) (v 0) := by
    linarith only [h₁,h₂,hL,h4,hlog']
  have ht : (-v 0)*(ε/(2*C)*A*log q.a) ≤ (ε/2)*log q.a := by
    rw [show (-v 0)*(ε/(2*C)*A*log q.a) = ((-v 0)*A)*(ε/(2*C)*log q.a) by ring]
    refine (mul_le_mul_of_nonneg_right hshort (by positivity)).trans_eq ?_
    field_simp [hC.ne']
  exact le_of_mul_le_mul_left (ht.trans hlast) hz

private theorem countMean_transport {d : ℕ} {w p : Fin (r+2) → ℝ} {u : ℝ}
    (he : w = p) (z : Saddle d w u) :
    (he ▸ z : Saddle d p u).countMean = z.countMean := by
  subst p
  rfl

/-- Every solution with this count is below any strict upper test tilt. -/
theorem Centered.tilt_lt {q : Configuration r} {n d : ℕ} {x : Sample r}
    (h : Centered q n d x) {u : ℝ} (z : Saddle d (ActiveReal.loads q) u) (hh : (n:ℝ) < z.countMean) :
    x.u < u := by
  by_contra! hu
  have hd := h.degree
  subst d
  let y : Saddle x.d (ActiveReal.loads q) x.u := h.loads ▸ x.z
  have hy : y.countMean = n := (countMean_transport h.loads x.z).trans h.mean
  rcases hu.eq_or_lt with he|he
  · subst u
    have hd : 2 ≤ x.d := by have := y.fits; unfold Fits at this; omega
    rw [z.eq y hd,hy] at hh
    exact (lt_irrefl _ hh)
  · have hp := mean_increasing (nonsingleton _ _) he y.count z.neg y.neg
      (funext fun i => (z.eqs i).trans (y.eqs i).symm)
    exact ((show z.countMean ≤ y.countMean from hp).trans_eq hy).not_gt hh

end
end Foulkes.FixedScale.Transition.ActiveReal
