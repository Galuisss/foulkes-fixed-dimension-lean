import Foulkes.FixedScale.Pressure
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Log

namespace Foulkes.FixedScale

noncomputable def thetaShape (θ y : ℝ) : ℝ :=
  if θ = 0 then y else (1 - Real.exp (-θ * y)) / θ

noncomputable def thetaLog (θ y : ℝ) : ℝ := Real.log (thetaShape θ y)

noncomputable def thetaLogDeriv (θ y : ℝ) : ℝ :=
  if θ = 0 then 1 / y else θ / (Real.exp (θ * y) - 1)

noncomputable def thetaLogSecond (θ y : ℝ) : ℝ :=
  if θ = 0 then -(1 / y ^ 2)
  else -(θ ^ 2 * Real.exp (θ * y) / (Real.exp (θ * y) - 1) ^ 2)

theorem thetaShape_pos {θ y : ℝ} (hy : 0 < y) : 0 < thetaShape θ y := by
  rcases lt_trichotomy θ 0 with hneg | hzero | hpos
  · rw [thetaShape, ite_eq_right hneg.ne]
    apply div_pos_of_neg_of_neg _ hneg
    apply sub_neg.mpr (Real.one_lt_exp_iff.mpr _)
    exact mul_pos (neg_pos.mpr hneg) hy
  · simpa [thetaShape, hzero] using hy
  · rw [thetaShape, ite_eq_right hpos.ne']
    apply div_pos _ hpos
    apply sub_pos.mpr (Real.exp_lt_one_iff.mpr _)
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hpos) hy

private theorem exp_degree_sub_one_ne_zero {θ y : ℝ} (hθ : θ ≠ 0) (hy : 0 < y) :
    Real.exp (θ * y) - 1 ≠ 0 := by
  rw [sub_ne_zero, ← Real.exp_zero]
  exact fun he ↦ mul_ne_zero hθ hy.ne' (Real.exp_injective he)

theorem hasDerivAt_thetaShape (θ y : ℝ) :
    HasDerivAt (thetaShape θ) (Real.exp (-θ * y)) y := by
  by_cases hθ : θ = 0
  · subst θ
    rw [show thetaShape 0 = id by funext z; simp [thetaShape]]
    simpa using hasDerivAt_id y
  · change HasDerivAt (fun z ↦ if θ = 0 then z else (1 - Real.exp (-θ * z)) / θ) _ y
    simp only [ite_eq_right hθ]
    have h := ((hasDerivAt_const y (1 : ℝ)).sub
      (((hasDerivAt_id y).const_mul (-θ)).exp)).div_const θ
    convert h using 1
    · simp only [Pi.sub_apply, id_eq]
    · simp only [zero_sub, id_eq, mul_one, mul_neg, neg_neg]
      field_simp

theorem hasDerivAt_thetaLog (θ : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (thetaLog θ) (thetaLogDeriv θ y) y := by
  change HasDerivAt (fun z ↦ Real.log (thetaShape θ z)) _ y
  have h := (hasDerivAt_thetaShape θ y).log (thetaShape_pos (θ := θ) hy).ne'
  convert h using 1
  by_cases hθ : θ = 0
  · simp [thetaLogDeriv, thetaShape, hθ]
  · have he := exp_degree_sub_one_ne_zero hθ hy
    rw [thetaLogDeriv, thetaShape, ite_eq_right hθ, ite_eq_right hθ, neg_mul, Real.exp_neg]
    field_simp

theorem hasDerivAt_thetaLogDeriv (θ : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (thetaLogDeriv θ) (thetaLogSecond θ y) y := by
  by_cases hθ : θ = 0
  · subst θ
    rw [show thetaLogDeriv 0 = (fun z : ℝ ↦ 1 / z) by funext z; simp [thetaLogDeriv],
      show thetaLogSecond 0 y = -(1 / y ^ 2) by simp [thetaLogSecond]]
    convert (hasDerivAt_id y).inv hy.ne' using 1
    · funext z
      simp [one_div]
    · simp [neg_div, one_div]
  change HasDerivAt (fun z ↦ if θ = 0 then 1 / z else θ / (Real.exp (θ * z) - 1)) _ y
  simp only [thetaLogSecond, ite_eq_right hθ]
  have h := (hasDerivAt_const y θ).div
    ((((hasDerivAt_id y).const_mul θ).exp).sub_const 1)
    (by simpa using exp_degree_sub_one_ne_zero hθ hy)
  convert h using 1
  · funext z
    rfl
  · simp only [zero_mul, id_eq, mul_one, zero_sub, neg_div]
    ring

private theorem abs_exp_sub_one_bound (z : ℝ) :
    |Real.exp z - 1| ≤ |z| * Real.exp |z| := by
  by_cases hz : 0 ≤ z
  · rw [abs_of_nonneg hz, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hz))]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-z)) (Real.exp_pos z).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
    linarith
  · have hz' := lt_of_not_ge hz
    rw [abs_of_neg hz', abs_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hz'))]
    calc
      _ ≤ -z := by linarith [Real.add_one_le_exp z]
      _ ≤ _ := le_mul_of_one_le_right (neg_pos.mpr hz').le (Real.one_le_exp (neg_pos.mpr hz').le)

theorem thetaLogSecond_le {θ y M B : ℝ} (hy : 0 < y) (hM : y ≤ M)
    (hB : 0 ≤ B) (hθy : |θ| * y ≤ B) :
    thetaLogSecond θ y ≤ -(Real.exp (-3 * B) / M^2) := by
  have hMp : 0 < M := hy.trans_le hM
  unfold thetaLogSecond
  split_ifs with hθ
  · apply neg_le_neg
    calc
      Real.exp (-3 * B) / M^2 ≤ 1 / M^2 :=
        div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith)) (sq_nonneg M)
      _ ≤ 1 / y^2 :=
        div_le_div_of_nonneg_left zero_le_one (pow_pos hy 2) (pow_le_pow_left₀ hy.le hM 2)
  have hz : |θ * y| ≤ B := by simpa [abs_mul, abs_of_pos hy] using hθy
  have hsq : (Real.exp (θ * y) - 1)^2 ≤ θ^2 * M^2 * (Real.exp B)^2 := by
    have h := (abs_exp_sub_one_bound (θ * y)).trans
      (mul_le_mul (show |θ * y| ≤ |θ| * M by
        rw [abs_mul, abs_of_pos hy]
        gcongr) (Real.exp_le_exp.mpr hz) (Real.exp_pos _).le (by positivity))
    have hp := pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa only [mul_pow, sq_abs] using hp
  have he : Real.exp (-3 * B) * (Real.exp B)^2 = Real.exp (-B) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hden : 0 < (Real.exp (θ * y) - 1)^2 := by
    simpa only [sq_abs] using pow_pos (abs_pos.mpr (exp_degree_sub_one_ne_zero hθ hy)) 2
  have hzneg : -B ≤ θ * y := by linarith [(neg_le_abs (θ * y)).trans hz]
  apply neg_le_neg
  apply (le_div_iff₀ hden).2
  calc
    _ ≤ Real.exp (-3 * B) / M^2 * (θ^2 * M^2 * (Real.exp B)^2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = θ^2 * Real.exp (-B) := by
      rw [← he]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hzneg) (sq_nonneg θ)


theorem intervalIntegrable_thetaLog (θ a b : ℝ) :
    IntervalIntegrable (thetaLog θ) MeasureTheory.volume a b := by
  have h : AnalyticOnNhd ℝ (thetaShape θ) (Set.uIcc a b) := by
    intro x _
    by_cases hθ : θ = 0
    · subst θ
      rw [show thetaShape 0 = id by funext z; simp [thetaShape]]
      exact analyticAt_id
    · change AnalyticAt ℝ (fun z ↦ if θ = 0 then z else (1 - Real.exp (-θ * z)) / θ) x
      simp only [ite_eq_right hθ]
      have hlin : AnalyticAt ℝ (fun z : ℝ ↦ -θ * z) x :=
        analyticAt_const.mul analyticAt_id
      exact (analyticAt_const.sub hlin.rexp).div_const
  exact h.meromorphicOn.intervalIntegrable_log

/-- Curvature of the concrete pressure gives a uniform gain for bounded
tilts and comparable degrees. -/
theorem thetaColorAction_total_gain {ι : Type*} {h : ι → ℝ} {s β θ C Θ : ℝ}
    (hh : HasSum h s) (h₀ : ∀ i, 0 ≤ h i)
    (hβ : 1 ≤ β) (hC : β ≤ C) (hs : s < 1) (hθ : |θ| ≤ Θ)
    (hpositive₁ : Summable (fun i ↦ logColorAction (thetaLog θ) 1 (h i)))
    (hpositiveβ : Summable (fun i ↦ logColorAction (thetaLog θ) β (h i))) :
    (Real.exp (-3 * (Θ * (C + 1))) / (C + 1)^2) * (β - 1) * s^2 / 2 ≤
      (logColorAction (thetaLog θ) 1 (β - s) + ∑' i, logColorAction (thetaLog θ) 1 (h i)) -
        (logColorAction (thetaLog θ) β (1 - s) + ∑' i, logColorAction (thetaLog θ) β (h i)) := by
  have hΘ : 0 ≤ Θ := (abs_nonneg _).trans hθ
  have hCp : 0 < C + 1 := by linarith
  have hpos (x : ℝ) (hx : x ∈ Set.Icc (1 - s) (β + s)) : 0 < x :=
    (sub_pos.mpr hs).trans_le hx.1
  refine logColorAction_total_gain (L' := thetaLogDeriv θ) (L'' := thetaLogSecond θ)
    hh h₀ hβ hs.le (by positivity) (fun a b _ _ ↦ intervalIntegrable_thetaLog θ a b)
    (fun x hx ↦ hasDerivAt_thetaLog θ (hpos x hx))
    (fun x hx ↦ hasDerivAt_thetaLogDeriv θ (hpos x hx)) ?_ hpositive₁ hpositiveβ
  intro x hx
  have hxC : x ≤ C + 1 := by linarith [hx.2]
  exact thetaLogSecond_le (hpos x hx) hxC (mul_nonneg hΘ hCp.le)
    (mul_le_mul hθ hxC (hpos x hx).le hΘ)

end Foulkes.FixedScale
