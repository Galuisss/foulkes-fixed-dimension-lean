import Foulkes.FixedScale.Gain
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic

open MeasureTheory Set

namespace Foulkes.FixedScale

private theorem exp_sub_one_le_mul_exp (z : ℝ) : Real.exp z - 1 ≤ z * Real.exp z := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-z)) (Real.exp_pos z).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith

/-- Bound the pressure increment by a geometric series, retaining the factor
that is linear in the difference of the degrees. -/
theorem pressure_increment_bound {c : ℕ → ℝ} {H B t u : ℝ}
    (hc₀ : ∀ j, 0 ≤ c j) (hc : ∀ j, c j ≤ H * B ^ (j + 1))
    (hH : 0 ≤ H) (hB : 0 ≤ B) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hq : t * B * Real.exp u ≤ 1 / 2) :
    Summable (fun j : ℕ ↦ t ^ (j + 1) * c j / ((j : ℝ) + 1) *
      (Real.exp (((j : ℝ) + 1) * u) - 1)) ∧
    0 ≤ (∑' j : ℕ, t ^ (j + 1) * c j / ((j : ℝ) + 1) *
      (Real.exp (((j : ℝ) + 1) * u) - 1)) ∧
    (∑' j : ℕ, t ^ (j + 1) * c j / ((j : ℝ) + 1) *
      (Real.exp (((j : ℝ) + 1) * u) - 1)) ≤ 2 * H * u * (t * B * Real.exp u) := by
  let q := t * B * Real.exp u
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q < 1 := lt_of_le_of_lt hq (by norm_num)
  let f (j : ℕ) : ℝ := t ^ (j + 1) * c j / ((j : ℝ) + 1) *
    (Real.exp (((j : ℝ) + 1) * u) - 1)
  have hf₀ (j : ℕ) : 0 ≤ f j := by
    have he : 0 ≤ Real.exp (((j : ℝ) + 1) * u) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by positivity))
    dsimp [f]
    exact mul_nonneg (by positivity [hc₀ j]) he
  have hfj (j : ℕ) : f j ≤ (H * u * q) * q ^ j := by
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have he : 0 ≤ Real.exp (((j : ℝ) + 1) * u) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by positivity))
    calc
      f j ≤ t ^ (j + 1) * (H * B ^ (j + 1)) / ((j : ℝ) + 1) *
          (Real.exp (((j : ℝ) + 1) * u) - 1) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hc j) (by positivity)) hj.le) he
      _ ≤ t ^ (j + 1) * (H * B ^ (j + 1)) / ((j : ℝ) + 1) *
          ((((j : ℝ) + 1) * u) * Real.exp (((j : ℝ) + 1) * u)) :=
        mul_le_mul_of_nonneg_left (exp_sub_one_le_mul_exp _) (by positivity)
      _ = (H * u * q) * q ^ j := by
        rw [← Nat.cast_succ, Real.exp_nat_mul]
        dsimp [q]
        rw [mul_pow, mul_pow, pow_succ t j, pow_succ B j, pow_succ (Real.exp u) j]
        field_simp
  have hgeom := summable_geometric_of_lt_one hq₀ hq₁
  have hg : Summable (fun j : ℕ ↦ (H * u * q) * q ^ j) := hgeom.mul_left _
  have hf : Summable f := hg.of_nonneg_of_le hf₀ hfj
  refine ⟨hf, tsum_nonneg hf₀, (hf.tsum_le_tsum hfj hg).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁]
  have hinv : (1 - q)⁻¹ ≤ (2 : ℝ) := by
    rw [← one_div]
    apply (div_le_iff₀ (sub_pos.mpr hq₁)).2
    change q ≤ 1 / 2 at hq
    linarith
  calc
    _ ≤ (H * u * q) * 2 := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by ring

/-- Integrating the curvature gap for the zero color and bounding each
positive color against the value at the origin. -/
theorem pressure_color_gain {ι : Type*} {h : ι → ℝ} {s κ : ℝ} {U : ℝ → ℝ}
    (hs : HasSum h s) (h₀ : ∀ i, 0 ≤ h i)
    (hU : ContinuousOn U (Icc (-s) s))
    (hneg : ∀ y ∈ Icc 0 s, U 0 + κ * y ≤ U (-y))
    (hpos : ∀ y ∈ Icc 0 s, U y ≤ U 0)
    (hcolors : Summable (fun i ↦ ∫ y in 0..h i, U y)) :
    κ * s^2 / 2 ≤
      (∫ y in 0..s, U (-y)) - ∑' i, ∫ y in 0..h i, U y := by
  have hs₀ : 0 ≤ s := hs.tsum_eq ▸ tsum_nonneg h₀
  have hi (i : ι) : h i ≤ s := hs.tsum_eq ▸ hs.summable.le_tsum i (fun j _ ↦ h₀ j)
  have hiU (i : ι) : IntervalIntegrable U volume 0 (h i) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (h₀ i)]
    exact hU.mono fun y hy ↦ ⟨by linarith [hy.1], hy.2.trans (hi i)⟩
  have hc (i : ι) : (∫ y in 0..h i, U y) ≤ h i * U 0 := by
    have hc := intervalIntegral.integral_mono_on (h₀ i) (hiU i) intervalIntegrable_const
      (fun y hy ↦ hpos y ⟨hy.1, hy.2.trans (hi i)⟩)
    simpa using hc
  have hc' : (∑' i, ∫ y in 0..h i, U y) ≤ s * U 0 := by
    have hmul := hs.mul_right (U 0)
    exact (hcolors.tsum_le_tsum hc hmul.summable).trans_eq hmul.tsum_eq
  have hiU' : IntervalIntegrable (fun y ↦ U (-y)) volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs₀]
    exact hU.comp continuous_neg.continuousOn fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hmain :=
    intervalIntegral.integral_mono_on hs₀
      ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 s)
      hiU' hneg
  simp only [Pi.add_apply, Pi.mul_apply, id_eq] at hmain
  rw [intervalIntegral.integral_add (f := fun _ : ℝ ↦ U 0) (g := fun x ↦ κ * x)
      intervalIntegrable_const ((continuous_const.mul continuous_id).intervalIntegrable 0 s),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id] at hmain
  simp at hmain
  rw [intervalIntegral.integral_comp_neg, neg_zero]
  linarith

private theorem difference_le_of_deriv_le {f f' : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hderiv : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hbound : ∀ x ∈ Ioo a b, f' x ≤ M) :
    f b - f a ≤ M * (b - a) := by
  rcases hab.lt_or_eq with h | rfl
  · have hcont : ContinuousOn f (Icc a b) :=
      continuousOn_of_forall_continuousAt fun x hx ↦ (hderiv x hx).continuousAt
    obtain ⟨x, hx, hs⟩ := exists_hasDerivAt_eq_slope f f' h hcont
      (fun y hy ↦ hderiv y (Ioo_subset_Icc_self hy))
    exact (div_le_iff₀ (sub_pos.mpr h)).1 (hs ▸ hbound x hx)
  · simp

/-- A uniform upper bound on the second derivative gives the two inequalities
for the pressure difference under translation by a degree increment. -/
theorem pressure_difference_of_curvature {L L' L'' : ℝ → ℝ} {β s κ : ℝ}
    (hβ : 1 ≤ β) (hs : 0 ≤ s) (hκ : 0 ≤ κ)
    (hL : ∀ x ∈ Icc (1 - s) (β + s), HasDerivAt L (L' x) x)
    (hL' : ∀ x ∈ Icc (1 - s) (β + s), HasDerivAt L' (L'' x) x)
    (hL'' : ∀ x ∈ Icc (1 - s) (β + s), L'' x ≤ -κ) :
    let U := fun y ↦ L (β + y) - L (1 + y)
    ContinuousOn U (Icc (-s) s) ∧
      (∀ y ∈ Icc 0 s, U 0 + (κ * (β - 1)) * y ≤ U (-y)) ∧
      (∀ y ∈ Icc 0 s, U y ≤ U 0) := by
  let U (y : ℝ) := L (β + y) - L (1 + y)
  let U' (y : ℝ) := L' (β + y) - L' (1 + y)
  have hd (y : ℝ) (hy : y ∈ Icc (-s) s) : HasDerivAt U (U' y) y := by
    have h₁ := hL (β + y) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have h₂ := hL (1 + y) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact (h₁.comp_const_add β y).sub (h₂.comp_const_add 1 y)
  have hU' (y : ℝ) (hy : y ∈ Icc (-s) s) : U' y ≤ -(κ * (β - 1)) := by
    have hd' := difference_le_of_deriv_le
      (f := L') (f' := L'') (a := 1 + y) (b := β + y) (M := -κ)
      (by linarith)
      (fun x hx ↦ hL' x ⟨by linarith [hy.1, hx.1], by linarith [hy.2, hx.2]⟩)
      (fun x hx ↦ hL'' x ⟨by linarith [hy.1, hx.1], by linarith [hy.2, hx.2]⟩)
    dsimp [U']
    nlinarith only [hd']
  change ContinuousOn U (Icc (-s) s) ∧ _ ∧ _
  refine ⟨continuousOn_of_forall_continuousAt fun y hy ↦ (hd y hy).continuousAt, ?_, ?_⟩
  · intro y hy
    have hslope := difference_le_of_deriv_le (f := U) (f' := U') (a := -y) (b := 0)
      (M := -(κ * (β - 1))) (by linarith [hy.1])
      (fun x hx ↦ hd x ⟨by linarith [hy.2, hx.1], by linarith [hx.2]⟩)
      (fun x hx ↦ hU' x ⟨by linarith [hy.2, hx.1], by linarith [hx.2]⟩)
    linarith
  · intro y hy
    have hslope := difference_le_of_deriv_le (f := U) (f' := U') (a := 0) (b := y)
      (M := -(κ * (β - 1))) hy.1
      (fun x hx ↦ hd x ⟨by linarith [hx.1], hx.2.trans hy.2⟩)
      (fun x hx ↦ hU' x ⟨by linarith [hx.1], hx.2.le.trans hy.2⟩)
    have hmul : 0 ≤ κ * (β - 1) * y := mul_nonneg (mul_nonneg hκ (sub_nonneg.mpr hβ)) hy.1
    linarith

noncomputable def logColorAction (L : ℝ → ℝ) (D h : ℝ) : ℝ :=
  ∫ y in 0..h, L (D + y) - L y

private theorem logColorAction_eq_primitive {L : ℝ → ℝ}
    (hL : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable L volume a b)
    {D h : ℝ} (hD : 0 ≤ D) (hh : 0 ≤ h) :
    logColorAction L D h =
      (∫ y in 0..D + h, L y) - (∫ y in 0..D, L y) - (∫ y in 0..h, L y) := by
  have hi : IntervalIntegrable (fun y ↦ L (D + y)) volume 0 h :=
    by simpa only [sub_self, add_sub_cancel_left] using
      (hL D (D + h) hD (add_nonneg hD hh)).comp_add_left D (by finiteness)
  unfold logColorAction
  rw [intervalIntegral.integral_sub (f := fun y ↦ L (D + y)) (g := L) hi (hL 0 h le_rfl hh),
    intervalIntegral.integral_comp_add_left, add_zero,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hL 0 D le_rfl hD) (hL D (D + h) hD (add_nonneg hD hh))]
  ring

theorem logColorAction_symm {L : ℝ → ℝ}
    (hL : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable L volume a b)
    {D h : ℝ} (hD : 0 ≤ D) (hh : 0 ≤ h) :
    logColorAction L D h = logColorAction L h D := by
  rw [logColorAction_eq_primitive hL hD hh, logColorAction_eq_primitive hL hh hD, add_comm h D]
  ring

private theorem logColorAction_difference {L : ℝ → ℝ}
    (hL : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable L volume a b)
    {β h : ℝ} (hβ : 1 ≤ β) (hh : 0 ≤ h) :
    logColorAction L 1 h - logColorAction L β h =
      -∫ y in 0..h, L (β + y) - L (1 + y) := by
  have hi (D : ℝ) (hD : 0 ≤ D) :
      IntervalIntegrable (fun y ↦ L (D + y)) volume 0 h :=
    by simpa only [sub_self, add_sub_cancel_left] using
      (hL D (D + h) hD (add_nonneg hD hh)).comp_add_left D (by finiteness)
  unfold logColorAction
  repeat rw [intervalIntegral.integral_sub (f := fun y ↦ L (_ + y))]
  · ring
  all_goals first | exact hL 0 h le_rfl hh | exact hi 1 zero_le_one |
    exact hi β (zero_le_one.trans hβ)

private theorem logColorAction_zero_difference {L : ℝ → ℝ}
    (hL : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable L volume a b)
    {β s : ℝ} (hβ : 1 ≤ β) (hs : s ≤ 1) (hs₀ : 0 ≤ s) :
    logColorAction L 1 (β - s) - logColorAction L β (1 - s) =
      ∫ y in 0..s, L (β + -y) - L (1 + -y) := by
  have hi (D : ℝ) (hD : s ≤ D) :
      IntervalIntegrable (fun y ↦ L (D - y)) volume 0 s := by
    have h := (hL D (D - s) (hs₀.trans hD) (sub_nonneg.mpr hD)).comp_sub_left D (by simp)
    simpa using h
  have hprim (D : ℝ) (hD : s ≤ D) :
      (∫ y in 0..D, L y) - (∫ y in 0..D - s, L y) = ∫ y in D - s..D, L y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hL 0 (D - s) le_rfl (sub_nonneg.mpr hD))
      (hL (D - s) D (sub_nonneg.mpr hD) (hs₀.trans hD))]
    ring
  simp only [← sub_eq_add_neg]
  rw [logColorAction_eq_primitive hL zero_le_one (sub_nonneg.mpr (hs.trans hβ)),
      logColorAction_eq_primitive hL (zero_le_one.trans hβ) (sub_nonneg.mpr hs)]
  rw [show 1 + (β - s) = β + (1 - s) by ring]
  rw [intervalIntegral.integral_sub (f := fun y ↦ L (β - y)) (g := fun y ↦ L (1 - y))
      (hi β (hs.trans hβ)) (hi 1 hs),
    intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_comp_sub_left,
    sub_zero, sub_zero, ← hprim β (hs.trans hβ), ← hprim 1 hs]
  ring

/-- Redistribute just the zero color when increasing the outer degree. -/
theorem logColorAction_total_gain {ι : Type*} {h : ι → ℝ} {s β κ : ℝ}
    {L L' L'' : ℝ → ℝ} (hh : HasSum h s) (h₀ : ∀ i, 0 ≤ h i)
    (hβ : 1 ≤ β) (hs : s ≤ 1) (hκ : 0 ≤ κ)
    (hI : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable L volume a b)
    (hL : ∀ x ∈ Icc (1 - s) (β + s), HasDerivAt L (L' x) x)
    (hL' : ∀ x ∈ Icc (1 - s) (β + s), HasDerivAt L' (L'' x) x)
    (hL'' : ∀ x ∈ Icc (1 - s) (β + s), L'' x ≤ -κ)
    (hpositive₁ : Summable (fun i ↦ logColorAction L 1 (h i)))
    (hpositiveβ : Summable (fun i ↦ logColorAction L β (h i))) :
    κ * (β - 1) * s^2 / 2 ≤
      (logColorAction L 1 (β - s) + ∑' i, logColorAction L 1 (h i)) -
        (logColorAction L β (1 - s) + ∑' i, logColorAction L β (h i)) := by
  have hs₀ : 0 ≤ s := hh.tsum_eq ▸ tsum_nonneg h₀
  obtain ⟨hU, hneg, hpos⟩ := pressure_difference_of_curvature hβ hs₀ hκ hL hL' hL''
  have hsummable : Summable (fun i ↦ ∫ y in 0..h i, L (β + y) - L (1 + y)) := by
    have hsub := hpositive₁.sub hpositiveβ
    simp only [logColorAction_difference hI hβ (h₀ _)] at hsub
    simpa using hsub.neg
  have hbound := pressure_color_gain hh h₀ hU hneg hpos hsummable
  have htsum := hpositive₁.tsum_sub hpositiveβ
  simp only [logColorAction_difference hI hβ (h₀ _), tsum_neg] at htsum
  linarith only [hbound, htsum, logColorAction_zero_difference hI hβ hs hs₀]

end Foulkes.FixedScale
