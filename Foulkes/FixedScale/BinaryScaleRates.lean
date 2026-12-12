import Foulkes.FixedScale.BinaryErrors
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Topology

namespace Foulkes.FixedScale

noncomputable def binaryInnerRadius (a M : ℝ) : ℝ := (Real.log a)^2/(M*Real.sqrt M)

theorem binary_log_pow_div_sqrt_scale_tendsto_zero {r : ℕ} {s : CaseSequence r}
    (ha : Tendsto (fun n ↦ (s n).a) atTop atTop) (hn : ∀ n, (s n).Normal) (p : ℕ) :
    Tendsto (fun n ↦ (Real.log (s n).a)^p/Real.sqrt (Real.sqrt (s n).m)) atTop (𝓝 0) := by
  have ha' : Tendsto (fun n ↦ ((s n).a : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
  have h := ((isLittleO_log_rpow_rpow_atTop (p : ℝ) (by norm_num : 0 < (1/4 : ℝ))).tendsto_div_nhds_zero).comp ha'
  simp only [Function.comp_def,Real.rpow_natCast] at h
  refine squeeze_zero' (Eventually.of_forall fun n ↦
    div_nonneg (pow_nonneg (s n).log_a_pos.le _) (Real.sqrt_nonneg _)) ?_ h
  apply Eventually.of_forall
  intro n
  have ha₀ := (s n).a_pos
  have hq : (((s n).a : ℝ)^(1/4 : ℝ)) = Real.sqrt (Real.sqrt (s n).a) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul ha₀.le]
    norm_num
  rw [hq]
  exact div_le_div_of_nonneg_left (pow_nonneg (s n).log_a_pos.le _)
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ha₀))
    (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (hn n).1.le))

theorem binary_scale_tendsto_atTop {r : ℕ} {s : CaseSequence r}
    (ha : Tendsto (fun n ↦ (s n).a) atTop atTop) (hn : ∀ n, (s n).Normal) :
    Tendsto (fun n ↦ Real.sqrt (s n).m) atTop atTop := by
  have ha' : Tendsto (fun n ↦ ((s n).a : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
  exact tendsto_atTop_mono (fun n ↦ Real.sqrt_le_sqrt (hn n).1.le) (Real.tendsto_sqrt_atTop.comp ha')

/-- The binary sequence assumptions give all three small local
parameters at the logarithmic cutoff. -/
theorem binary_radius_rates {r : ℕ} {s : CaseSequence r}
    (ha : Tendsto (fun n ↦ (s n).a) atTop atTop) (hn : ∀ n, (s n).Normal)
    (hsmall : Tendsto (fun n ↦ ((s n).tail : ℝ)/Real.sqrt (s n).m) atTop (𝓝 0))
    {L : ℝ} (hL : 0 < L)
    (hsize : ∀ᶠ n in atTop, ((s n).a : ℝ) ≤ L*Real.sqrt (s n).m*Real.log (s n).a) :
    let M (n : ℕ) := Real.sqrt (s n).m
    let H (n : ℕ) := binaryInnerRadius (s n).a (M n)
    Tendsto H atTop (𝓝 0) ∧ Tendsto (fun n ↦ ((s n).a+(s n).b+(s n).tail : ℕ)*H n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ((s n).b : ℝ)*(M n)^3*(H n)^3) atTop (𝓝 0) := by
  intro M H
  have hM := binary_scale_tendsto_atTop ha hn
  have hMp (n : ℕ) : 0 < M n := Real.sqrt_pos.mpr ((s n).normal_m_pos (hn n))
  have hH (n : ℕ) : 0 ≤ H n := by unfold H binaryInnerRadius; positivity
  have hLsize : ∀ᶠ n in atTop,
      ((s n).tail : ℝ) ≤ M n ∧ ((s n).b : ℝ) ≤ 2*(s n).a ∧ 1 ≤ Real.log (s n).a ∧ 1 ≤ M n := by
    have ha' : Tendsto (fun n ↦ ((s n).a : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
    filter_upwards [(tendsto_order.1 hsmall).2 1 zero_lt_one, (Real.tendsto_log_atTop.comp ha').eventually_ge_atTop 1,
      hM.eventually_ge_atTop 1] with n hn' hlog hm
    have h : ((s n).tail : ℝ) ≤ M n := by simpa only [one_mul] using (div_le_iff₀ (hMp n)).1 hn'.le
    exact ⟨h,(s n).binary_b_le_twice (hn n) h,hlog,hm⟩
  refine ⟨?_,?_,?_⟩
  · refine squeeze_zero' (Eventually.of_forall hH) ?_ (binary_log_pow_div_sqrt_scale_tendsto_zero ha hn 2)
    filter_upwards [hLsize] with n hn'
    unfold H binaryInnerRadius
    apply div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr (hMp n))
    exact le_mul_of_one_le_left (by positivity) hn'.2.2.2
  · have hh := (binary_log_pow_div_sqrt_scale_tendsto_zero ha hn 3).const_mul (3*L+1)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (by positivity) (hH n)) ?_
      (by simpa only [mul_zero] using hh)
    filter_upwards [hLsize,hsize] with n h hsize'
    let T := Real.log (s n).a
    have hdiam : (((s n).a+(s n).b+(s n).tail : ℕ) : ℝ) ≤ (3*L+1)*M n*T := by
      push_cast
      have hMT : M n ≤ M n*T := le_mul_of_one_le_right (hMp n).le h.2.2.1
      nlinarith only [h.1,h.2.1,hMT,hsize']
    calc
      _ ≤ ((3*L+1)*M n*T)*H n := mul_le_mul_of_nonneg_right hdiam (hH n)
      _ = (3*L+1)*(T^3/Real.sqrt (M n)) := by
        unfold H binaryInnerRadius T
        field_simp [(hMp n).ne',(Real.sqrt_pos.mpr (hMp n)).ne']
  · have hh := (binary_log_pow_div_sqrt_scale_tendsto_zero ha hn 7).const_mul (2*L)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (hMp n).le _))
      (pow_nonneg (hH n) _)) ?_ (by simpa only [mul_zero] using hh)
    filter_upwards [hLsize,hsize] with n h hsize'
    let T := Real.log (s n).a
    have hb : ((s n).b : ℝ) ≤ 2*L*M n*T := by linarith only [h.2.1,hsize']
    calc
      _ ≤ (2*L*M n*T)*(M n)^3*(H n)^3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (pow_nonneg (hMp n).le _)) (pow_nonneg (hH n) _)
      _ = 2*L*(T^7/Real.sqrt (M n)) := by
        have hsq := Real.sq_sqrt (hMp n).le
        unfold H binaryInnerRadius T
        field_simp [(hMp n).ne',(Real.sqrt_pos.mpr (hMp n)).ne']
        rw [hsq]
        ring

end Foulkes.FixedScale
