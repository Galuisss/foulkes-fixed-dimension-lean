import Foulkes.FixedScale.ThetaPressure

open MeasureTheory Set Filter Topology

namespace Foulkes.FixedScale

noncomputable def binaryPotential (z : ℝ) : ℝ := -Real.log (1 - Real.exp z)

noncomputable def binaryDensity (z : ℝ) : ℝ := Real.exp z / (1 - Real.exp z)

noncomputable def binaryPressure (D q θ : ℝ) : ℝ :=
  ∫ y in 0..D, binaryPotential (q - θ * y)

noncomputable def thetaSaddle (D θ h : ℝ) : ℝ :=
  Real.log (thetaShape θ h / thetaShape θ (D + h))

private theorem exp_complement_pos {z : ℝ} (hz : z < 0) : 0 < 1 - Real.exp z :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr hz)

theorem hasDerivAt_binaryPotential {z : ℝ} (hz : z < 0) :
    HasDerivAt binaryPotential (binaryDensity z) z := by
  have h := (((hasDerivAt_const z (1 : ℝ)).sub (Real.hasDerivAt_exp z)).log
    (exp_complement_pos hz).ne').neg
  change HasDerivAt (fun w ↦ -Real.log (1 - Real.exp w)) (binaryDensity z) z
  simpa only [binaryDensity, Pi.sub_apply, Pi.neg_def, zero_sub, neg_div, neg_neg] using h

theorem binaryPotential_support {z w : ℝ} (hz : z < 0) (hw : w < 0) :
    binaryPotential z + binaryDensity z * (w - z) ≤ binaryPotential w := by
  have hz' := exp_complement_pos hz
  have hw' := exp_complement_pos hw
  have he : Real.exp z * (w - z) ≤ Real.exp w - Real.exp z := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (w - z)) (Real.exp_pos z).le
    rw [← Real.exp_add, sub_add_cancel] at h
    linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hw' hz')
  rw [Real.log_div hw'.ne' hz'.ne'] at hlog
  have hratio : (1 - Real.exp w) / (1 - Real.exp z) - 1 =
      -((Real.exp w - Real.exp z) / (1 - Real.exp z)) := by field_simp; ring
  rw [hratio] at hlog
  unfold binaryPotential binaryDensity
  rw [div_mul_eq_mul_div]
  linarith only [hlog, div_le_div_of_nonneg_right he hz'.le]

private theorem thetaShape_strictMono (θ : ℝ) : StrictMono (thetaShape θ) :=
  strictMono_of_deriv_pos fun y ↦ by
    rw [(hasDerivAt_thetaShape θ y).deriv]
    exact Real.exp_pos _

private theorem thetaShape_reflect (θ y : ℝ) :
    thetaShape (-θ) y = Real.exp (θ * y) * thetaShape θ y := by
  by_cases hθ : θ = 0
  · simp [thetaShape, hθ]
  · rw [thetaShape, thetaShape, ite_eq_right hθ, ite_eq_right (neg_ne_zero.mpr hθ),
      neg_neg, neg_mul, Real.exp_neg]
    field_simp
    ring

private theorem exp_thetaSaddle {D θ h : ℝ} (hD : 0 < D) (hh : 0 < h) :
    Real.exp (thetaSaddle D θ h) = thetaShape θ h / thetaShape θ (D + h) :=
  Real.exp_log (div_pos (thetaShape_pos hh) (thetaShape_pos (add_pos hD hh)))

theorem thetaSaddle_admissible {D θ h : ℝ} (hD : 0 < D) (hh : 0 < h) :
    thetaSaddle D θ h < min 0 (θ * D) := by
  have ha : Real.exp (thetaSaddle D θ h) < 1 := by
    rw [exp_thetaSaddle hD hh, div_lt_one (thetaShape_pos (add_pos hD hh))]
    exact thetaShape_strictMono θ (by linarith)
  have hb : Real.exp (thetaSaddle D θ h - θ * D) =
      thetaShape (-θ) h / thetaShape (-θ) (D + h) := by
    rw [Real.exp_sub, exp_thetaSaddle hD hh, thetaShape_reflect, thetaShape_reflect,
      mul_add, Real.exp_add]
    field_simp [Real.exp_ne_zero, (thetaShape_pos (θ := θ) (add_pos hD hh)).ne']
  have hb' : Real.exp (thetaSaddle D θ h - θ * D) < 1 := by
    rw [hb, div_lt_one (thetaShape_pos (add_pos hD hh))]
    exact thetaShape_strictMono (-θ) (by linarith)
  exact lt_min (Real.exp_lt_one_iff.mp ha) (sub_neg.mp (Real.exp_lt_one_iff.mp hb'))

theorem pressure_argument_neg {q θ D y : ℝ} (hq : q < min 0 (θ * D))
    (hy : y ∈ Icc 0 D) : q - θ * y < 0 := by
  have ha := hq.trans_le (min_le_left _ _)
  have hb := hq.trans_le (min_le_right _ _)
  by_cases hθ : 0 ≤ θ
  · linarith [mul_nonneg hθ hy.1]
  · linarith [mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge hθ)]

theorem binaryPotential_intervalIntegrable {D q θ : ℝ} (hD : 0 ≤ D)
    (hq : q < min 0 (θ * D)) :
    IntervalIntegrable (fun y ↦ binaryPotential (q - θ * y)) volume 0 D := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hD]
  have hc : Continuous (fun y : ℝ ↦ q - θ * y) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  refine continuousOn_of_forall_continuousAt fun y hy ↦ ?_
  have hb : ContinuousAt binaryPotential ((fun x : ℝ ↦ q - θ * x) y) :=
    (hasDerivAt_binaryPotential (pressure_argument_neg hq hy)).continuousAt
  exact hb.comp (f := fun x : ℝ ↦ q - θ * x) hc.continuousAt

theorem binaryDensity_intervalIntegrable {D q θ : ℝ} (hD : 0 ≤ D)
    (hq : q < min 0 (θ * D)) :
    IntervalIntegrable (fun y ↦ binaryDensity (q - θ * y)) volume 0 D := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hD]
  have h : Continuous (fun y : ℝ ↦ Real.exp (q - θ * y)) :=
    Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul continuous_id))
  exact h.continuousOn.div (continuous_const.sub h).continuousOn fun y hy ↦
    (exp_complement_pos (pressure_argument_neg hq hy)).ne'

/-- A prescribed mass gives a global minimum of the single-color pressure. -/
theorem binaryPressure_min_of_mass {D q₀ θ h : ℝ} (hD : 0 ≤ D)
    (hq₀ : q₀ < min 0 (θ * D))
    (hmass : (∫ y in 0..D, binaryDensity (q₀ - θ * y)) = h) :
    ∀ q < min 0 (θ * D), binaryPressure D q₀ θ - h * q₀ ≤ binaryPressure D q θ - h * q := by
  intro q hq
  have hi₀ := binaryPotential_intervalIntegrable hD hq₀
  have hi := binaryPotential_intervalIntegrable hD hq
  have hid := binaryDensity_intervalIntegrable hD hq₀
  have hintegral := intervalIntegral.integral_mono_on hD (hi₀.add (hid.mul_const (q - q₀))) hi
    (fun y hy ↦ by
      simpa only [Pi.add_apply, sub_sub_sub_cancel_right] using
        binaryPotential_support (pressure_argument_neg hq₀ hy) (pressure_argument_neg hq hy))
  rw [intervalIntegral.integral_add hi₀ (hid.mul_const (q - q₀)),
    intervalIntegral.integral_mul_const, hmass] at hintegral
  unfold binaryPressure
  linarith

private theorem thetaSaddle_complement {D θ h : ℝ} (hD : 0 < D) (hh : 0 < h) (hθ : θ ≠ 0) :
    1 - Real.exp (thetaSaddle D θ h - θ * D) =
      Real.exp (θ * h) * (1 - Real.exp (thetaSaddle D θ h)) := by
  let z := Real.exp (-θ * h)
  let w := Real.exp (-θ * D)
  have he : Real.exp (-θ * (D + h)) = z * w := by
    dsimp [z, w]
    rw [← Real.exp_add]
    congr 1
    ring
  have hzw : 1 - z * w ≠ 0 := by
    rw [← he, sub_ne_zero, ← Real.exp_zero]
    exact fun h ↦ mul_ne_zero (neg_ne_zero.mpr hθ) (add_pos hD hh).ne'
      (Real.exp_injective h).symm
  have heq : Real.exp (thetaSaddle D θ h) = (1 - z) / (1 - z * w) := by
    rw [exp_thetaSaddle hD hh, thetaShape, thetaShape, ite_eq_right hθ, ite_eq_right hθ, he]
    change ((1 - z) / θ) / ((1 - z * w) / θ) = _
    field_simp
  have hz : Real.exp (θ * h) = z⁻¹ := by rw [show z = Real.exp (-(θ * h)) by simp [z], Real.exp_neg, inv_inv]
  rw [show thetaSaddle D θ h - θ * D = thetaSaddle D θ h + (-θ) * D by ring,
    Real.exp_add, heq, hz]
  change 1 - ((1 - z) / (1 - z * w) * w) = _
  have hz₀ : z ≠ 0 := Real.exp_ne_zero _
  field_simp
  ring

theorem binaryPressure_saddle_mass {D θ h : ℝ} (hD : 0 < D) (hh : 0 < h) :
    (∫ y in 0..D, binaryDensity (thetaSaddle D θ h - θ * y)) = h := by
  let q := thetaSaddle D θ h
  have hq := thetaSaddle_admissible (θ := θ) hD hh
  by_cases hθ : θ = 0
  · subst θ
    have hp := exp_thetaSaddle (θ := 0) hD hh
    simp [thetaShape] at hp
    simp only [zero_mul, sub_zero, intervalIntegral.integral_const, smul_eq_mul,
      binaryDensity, hp]
    have hden : 1 - h / (D + h) = D / (D + h) := by field_simp; ring
    rw [hden]
    field_simp
  change (∫ y in 0..D, binaryDensity (q - θ * y)) = h
  have hid := binaryDensity_intervalIntegrable hD.le hq
  have hi : ∀ y ∈ uIcc 0 D,
      HasDerivAt (fun y ↦ binaryPotential (q - θ * y)) (-θ * binaryDensity (q - θ * y)) y := by
    intro y hy
    have hy' : y ∈ Icc 0 D := by rwa [uIcc_of_le hD.le] at hy
    have hv := (hasDerivAt_const y q).sub ((hasDerivAt_id y).const_mul θ)
    simpa only [Function.comp_def, Pi.sub_apply, id_eq, mul_one, zero_sub, mul_comm] using
      (hasDerivAt_binaryPotential (pressure_argument_neg hq hy')).comp y hv
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hi (hid.const_mul (-θ))
  rw [intervalIntegral.integral_const_mul, mul_zero, sub_zero] at hFTC
  have hends : binaryPotential (q - θ * D) - binaryPotential q = -θ * h := by
    have hb := exp_complement_pos (hq.trans_le (min_le_left _ _))
    unfold binaryPotential
    rw [thetaSaddle_complement hD hh hθ, Real.log_mul (Real.exp_ne_zero _) hb.ne', Real.log_exp]
    ring
  rw [hends] at hFTC
  exact mul_left_cancel₀ (neg_ne_zero.mpr hθ) hFTC

theorem binaryPressure_saddle_min {D θ h : ℝ} (hD : 0 < D) (hh : 0 < h) :
    ∀ q < min 0 (θ * D),
      binaryPressure D (thetaSaddle D θ h) θ - h * thetaSaddle D θ h ≤
        binaryPressure D q θ - h * q :=
  binaryPressure_min_of_mass hD.le (thetaSaddle_admissible hD hh)
    (binaryPressure_saddle_mass hD hh)


noncomputable def binaryLegendre (D θ h : ℝ) : ℝ :=
  binaryPressure D (thetaSaddle D θ h) θ - h * thetaSaddle D θ h

private theorem continuousAt_thetaSaddle {D θ h : ℝ} (hD : 0 < D) (hh : 0 < h) :
    ContinuousAt (thetaSaddle D θ) h := by
  have ha : ContinuousAt (fun x ↦ thetaShape θ (D + x)) h :=
    (hasDerivAt_thetaShape θ (D + h)).continuousAt.comp
      (f := fun x : ℝ ↦ D + x) (continuous_const.add continuous_id).continuousAt
  exact ((hasDerivAt_thetaShape θ h).continuousAt.div ha (thetaShape_pos (add_pos hD hh)).ne').log
    (div_pos (thetaShape_pos hh) (thetaShape_pos (add_pos hD hh))).ne'

/-- The minimizing saddle gives the derivative of the Legendre value by
comparing the objective at the two optimizers. -/
theorem hasDerivAt_binaryLegendre {D θ h : ℝ} (hD : 0 < D) (hh : 0 < h) :
    HasDerivAt (binaryLegendre D θ) (-thetaSaddle D θ h) h := by
  let q := thetaSaddle D θ
  let J := binaryLegendre D θ
  have hq : Tendsto (fun x ↦ -q x) (𝓝[≠] h) (𝓝 (-q h)) :=
    ((continuousAt_thetaSaddle hD hh).neg.tendsto).mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun _ : ℝ ↦ -q h) (𝓝[≠] h) (𝓝 (-q h)) := tendsto_const_nhds
  have hleft : Tendsto (fun x ↦ min (-q x) (-q h)) (𝓝[≠] h) (𝓝 (-q h)) := by
    simpa only [min_self] using hq.min hc
  have hright : Tendsto (fun x ↦ max (-q x) (-q h)) (𝓝[≠] h) (𝓝 (-q h)) := by
    simpa only [max_self] using hq.max hc
  have hbound : ∀ᶠ x in 𝓝[≠] h,
      min (-q x) (-q h) ≤ (J x - J h) / (x - h) ∧
      (J x - J h) / (x - h) ≤ max (-q x) (-q h) := by
    have hpos : ∀ᶠ x in 𝓝[≠] h, 0 < x :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hh)
    have hne : ∀ᶠ x in 𝓝[≠] h, x ≠ h := self_mem_nhdsWithin
    filter_upwards [hpos, hne] with x hx hxh
    have hu := binaryPressure_saddle_min (θ := θ) hD hx (q h) (thetaSaddle_admissible hD hh)
    have hl := binaryPressure_saddle_min (θ := θ) hD hh (q x) (thetaSaddle_admissible hD hx)
    have hup : J x - J h ≤ (-q h) * (x - h) := by
      dsimp [J, binaryLegendre, q] at *
      linarith
    have hlo : (-q x) * (x - h) ≤ J x - J h := by
      dsimp [J, binaryLegendre, q] at *
      linarith
    rcases hxh.lt_or_gt with hxh | hxh
    · exact ⟨(min_le_right _ _).trans ((le_div_iff_of_neg (sub_neg.mpr hxh)).2 hup),
        ((div_le_iff_of_neg (sub_neg.mpr hxh)).2 hlo).trans (le_max_left _ _)⟩
    · exact ⟨(min_le_left _ _).trans ((le_div_iff₀ (sub_pos.mpr hxh)).2 hlo),
        ((div_le_iff₀ (sub_pos.mpr hxh)).2 hup).trans (le_max_right _ _)⟩
  rw [hasDerivAt_iff_tendsto_slope]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft hright
  · exact hbound.mono fun x hx ↦ by simpa only [slope_def_field] using hx.1
  · exact hbound.mono fun x hx ↦ by simpa only [slope_def_field] using hx.2

theorem binaryPotential_nonneg {z : ℝ} (hz : z < 0) : 0 ≤ binaryPotential z :=
  neg_nonneg.mpr (Real.log_nonpos (exp_complement_pos hz).le (by linarith [Real.exp_pos z]))

private theorem binaryPotential_mono {z w : ℝ} (hzw : z ≤ w) (hw : w < 0) :
    binaryPotential z ≤ binaryPotential w :=
  neg_le_neg (Real.log_le_log (exp_complement_pos hw)
    (sub_le_sub_left (Real.exp_le_exp.mpr hzw) 1))

private theorem binaryPotential_tendsto_zero : Tendsto binaryPotential atBot (𝓝 0) := by
  change Tendsto (fun x ↦ -Real.log (1 - Real.exp x)) atBot (𝓝 0)
  have hc : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) atBot (𝓝 1) := tendsto_const_nhds
  have h : Tendsto (fun x ↦ 1 - Real.exp x) atBot (𝓝 1) := by
    simpa only [sub_zero] using hc.sub Real.tendsto_exp_atBot
  have hl := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h
  simpa only [binaryPotential, Function.comp_def, Real.log_one, neg_zero] using hl.neg

private theorem binaryLegendre_tendsto_zero {D θ : ℝ} (hD : 0 < D) :
    Tendsto (binaryLegendre D θ) (𝓝[>] 0) (𝓝 0) := by
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  refine tendsto_order.2 ⟨fun c hc ↦ hpos.mono fun h hh ↦ hc.trans_le ?_, fun c hc ↦ ?_⟩
  · have hq := thetaSaddle_admissible (θ := θ) hD hh
    have hp : 0 ≤ binaryPressure D (thetaSaddle D θ h) θ :=
      intervalIntegral.integral_nonneg hD.le fun y hy ↦
        binaryPotential_nonneg (pressure_argument_neg hq hy)
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hh.le
      ((hq.trans_le (min_le_left _ _)).le)).trans hp)
  · obtain ⟨z, hz, hzsmall⟩ := ((eventually_lt_atBot (0 : ℝ)).and
      ((tendsto_order.1 binaryPotential_tendsto_zero).2 (c / (2 * D)) (by positivity))).exists
    let q := z + min 0 (θ * D)
    have hq : q < min 0 (θ * D) := by dsimp [q]; linarith
    have hq₀ : q < 0 := hq.trans_le (min_le_left _ _)
    have hp : binaryPressure D q θ ≤ D * binaryPotential z := by
      have h := intervalIntegral.integral_mono_on hD.le
        (binaryPotential_intervalIntegrable hD.le hq) intervalIntegrable_const
        (fun y hy ↦ binaryPotential_mono (show q - θ * y ≤ z by
          by_cases hθ : 0 ≤ θ
          · linarith [min_le_left (0 : ℝ) (θ * D), mul_nonneg hθ hy.1]
          · linarith [min_le_right (0 : ℝ) (θ * D), mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge hθ)]) hz)
      simpa [binaryPressure] using h
    have hp' : binaryPressure D q θ < c / 2 :=
      hp.trans_lt (by nlinarith [(lt_div_iff₀ (show 0 < 2 * D by positivity)).1 hzsmall])
    have hε : 0 < c / (-2 * q) := div_pos hc (mul_pos_of_neg_of_neg (by norm_num) hq₀)
    filter_upwards [hpos, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)] with h hh hlim
    have hlim' := (lt_div_iff₀ (mul_pos_of_neg_of_neg (by norm_num : (-2 : ℝ) < 0) hq₀)).1 hlim
    exact (binaryPressure_saddle_min hD hh q hq).trans_lt (by linarith)

private theorem neg_thetaSaddle_eq_logColor {D θ h : ℝ} (hD : 0 < D) (hh : 0 < h) :
    -thetaSaddle D θ h = thetaLog θ (D + h) - thetaLog θ h := by
  rw [thetaSaddle, Real.log_div (thetaShape_pos hh).ne' (thetaShape_pos (add_pos hD hh)).ne']
  unfold thetaLog
  ring

/-- The exact value at the positive-mass saddle equals the integral action. -/
theorem binaryLegendre_eq_logColorAction {D θ h : ℝ} (hD : 0 < D) (hh : 0 < h) :
    binaryLegendre D θ h = logColorAction (thetaLog θ) D h := by
  have hi : IntervalIntegrable (fun y ↦ thetaLog θ (D + y) - thetaLog θ y) volume 0 h := by
    have hshift : IntervalIntegrable (fun y ↦ thetaLog θ (D + y)) volume 0 h := by
      simpa only [sub_self, add_sub_cancel_left] using
        (intervalIntegrable_thetaLog θ D (D + h)).comp_add_left D (by finiteness)
    exact hshift.sub (intervalIntegrable_thetaLog θ 0 h)
  have hFTC :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hh
      (f := binaryLegendre D θ) (f' := fun y ↦ thetaLog θ (D + y) - thetaLog θ y)
      (fun y hy ↦ (neg_thetaSaddle_eq_logColor hD hy.1) ▸ hasDerivAt_binaryLegendre hD hy.1)
      hi (binaryLegendre_tendsto_zero hD)
      ((hasDerivAt_binaryLegendre hD hh).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  simpa [logColorAction] using hFTC.symm

end Foulkes.FixedScale
