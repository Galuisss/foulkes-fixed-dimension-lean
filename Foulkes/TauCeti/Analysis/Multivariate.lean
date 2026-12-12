/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Adapted for Lean 4.35 by the Foulkes project. Consolidated the norm, power and Haar-measure lemmas used by the multivariate limit.
-/
import Foulkes.TauCeti.Analysis.Bilinear
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Filter MeasureTheory Module Topology
open scoped Real

theorem _root_.ContinuousOn.le_of_ae_le {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] [TopologicalSpace Y] [Preorder Y]
    [OrderClosedTopology Y] {f g : X → Y} {U : Set X} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hg : ContinuousOn g U) (h : f ≤ᵐ[μ.restrict U] g) : ∀ x ∈ U, f x ≤ g x := by
  -- The points of `U` where `f ≤ g` fails form an open null set, hence an empty one.
  have hW : IsOpen (U ∩ (fun y ↦ (f y, g y)) ⁻¹' {p : Y × Y | p.1 ≤ p.2}ᶜ) :=
    (hf.prodMk hg).isOpen_inter_preimage hU OrderClosedTopology.isClosed_le'.isOpen_compl
  have hnull : μ (U ∩ (fun y ↦ (f y, g y)) ⁻¹' {p : Y × Y | p.1 ≤ p.2}ᶜ) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 (ae_imp_of_ae_restrict h))
    exact fun y hy hle ↦ hy.2 (hle hy.1)
  intro x hx
  by_contra hfg
  exact (hW.eq_empty_of_measure_zero hnull).subset ⟨hx, hfg⟩

theorem _root_.Continuous.ae_le_iff_le {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] [TopologicalSpace Y] [Preorder Y]
    [OrderClosedTopology Y] {f g : X → Y} (hf : Continuous f) (hg : Continuous g) :
    f ≤ᵐ[μ] g ↔ f ≤ g :=
  ⟨fun h x => ContinuousOn.le_of_ae_le isOpen_univ hf.continuousOn hg.continuousOn
    (by rwa [Measure.restrict_univ]) x trivial, Eventually.of_forall⟩

namespace Real

theorem tendsto_one_add_div_rpow_mul_exp (a b : ℝ) :
    Tendsto (fun x : ℝ ↦ (1 + a / x) ^ (b * x)) atTop (𝓝 (exp (a * b))) := by
  have h1 : Tendsto (fun x : ℝ ↦ ((1 + a / x) ^ x) ^ b) atTop (𝓝 (exp a ^ b)) :=
    (tendsto_one_add_div_rpow_exp a).rpow_const (Or.inl (exp_pos _).ne')
  rw [← exp_mul] at h1
  have hpos : ∀ᶠ x : ℝ in atTop, 0 ≤ 1 + a / x := by
    have h0 : Tendsto (fun x : ℝ ↦ 1 + a / x) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_id (α := ℝ)))
    exact (h0.eventually (lt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  refine h1.congr' ?_
  filter_upwards [hpos] with x hbase
  rw [← rpow_mul hbase, mul_comm x b]

end Real

namespace TauCeti

theorem norm_sqrt_smul_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ}
    (ha : 0 ≤ a) (x : E) : ‖√a • x‖ ^ 2 = a * ‖x‖ ^ 2 := by
  simp [norm_smul, mul_pow, Real.sq_sqrt ha]

theorem norm_inv_sqrt_smul_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ}
    (ha : 0 ≤ a) (x : E) : ‖(√a)⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / a := by
  simp [norm_smul, mul_pow, Real.sq_sqrt ha, div_eq_inv_mul]

theorem rpow_neg_one_add_div_le {u p q : ℝ} (hu : 0 ≤ u) (hp : 0 < p) (hpq : p ≤ q) :
    (1 + u / q) ^ (-q) ≤ (1 + u / p) ^ (-p) := by
  have hq : 0 < q := hp.trans_le hpq
  have hqp : 1 ≤ q / p := (one_le_div hp).mpr hpq
  have hber : 1 + u / p ≤ (1 + u / q) ^ (q / p) := by
    have h := one_add_mul_self_le_rpow_one_add (div_nonneg hu hq.le |>.trans' (by linarith)) hqp
    refine le_trans (le_of_eq ?_) h
    field_simp
  have hpow : (1 + u / p) ^ p ≤ (1 + u / q) ^ q := by
    calc (1 + u / p) ^ p ≤ ((1 + u / q) ^ (q / p)) ^ p :=
          Real.rpow_le_rpow (by positivity) hber hp.le
      _ = (1 + u / q) ^ q := by
          rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ q hp.ne']
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) p) hpow

theorem integrable_rpow_neg_one_add_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {c r : ℝ} (hc : 0 < c) (hr : (finrank ℝ E : ℝ) < r) :
    Integrable (fun v : E ↦ (1 + c * ‖v‖ ^ 2) ^ (-r / 2)) μ := by
  have hbase := integrable_rpow_neg_one_add_norm_sq (μ := μ) hr
  have hsqrt : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  refine (hbase.comp_smul hsqrt).congr (.of_forall fun v ↦ ?_)
  dsimp only
  rw [TauCeti.norm_sqrt_smul_sq hc.le v]

open Complex

private theorem inv_sqrt_natCast_ne_zero {t : ℕ} (ht : 1 ≤ t) : (Real.sqrt t)⁻¹ ≠ 0 :=
  inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht)).ne'

private theorem tendsto_rescaled_norm_sq_majorant {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (c γ : ℝ) (v : E) :
    Tendsto (fun t : ℕ ↦ (1 + c * ‖(Real.sqrt t)⁻¹ • v‖ ^ 2) ^ (-(γ * t)))
      atTop (𝓝 (Real.exp (-(γ * c * ‖v‖ ^ 2)))) := by
  have h1 := (Real.tendsto_one_add_div_rpow_mul_exp (c * ‖v‖ ^ 2) (-γ)).comp
    tendsto_natCast_atTop_atTop
  have hlim : Real.exp (c * ‖v‖ ^ 2 * -γ) = Real.exp (-(γ * c * ‖v‖ ^ 2)) := by ring_nf
  rw [hlim] at h1
  refine h1.congr' (.of_forall fun t ↦ ?_)
  simp only [Function.comp_apply]
  rw [TauCeti.norm_inv_sqrt_smul_sq (Nat.cast_nonneg t) v, mul_div_assoc, neg_mul]

/-- **Pointwise lower bound via Laplace's method**: if `f t ((Real.sqrt t)⁻¹ • v)` converges to
`Complex.exp (-z)` and is eventually bounded by
`(1 + c * ‖(Real.sqrt t)⁻¹ • v‖ ^ 2) ^ (-(γ * t))`, then `γ * c * ‖v‖ ^ 2 ≤ z.re`. -/
theorem mul_norm_sq_le_re_of_laplaceMethod {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {c γ : ℝ} {f : ℕ → E → ℂ} {v : E} {z : ℂ}
    (hlim : Tendsto (fun t : ℕ ↦ f t ((Real.sqrt t)⁻¹ • v)) atTop (𝓝 (Complex.exp (-z))))
    (hmaj : ∀ᶠ t in atTop,
      ‖f t ((Real.sqrt t)⁻¹ • v)‖ ≤ (1 + c * ‖(Real.sqrt t)⁻¹ • v‖ ^ 2) ^ (-(γ * t))) :
    γ * c * ‖v‖ ^ 2 ≤ z.re := by
  have hnorm : Tendsto (fun t : ℕ ↦ ‖f t ((Real.sqrt t)⁻¹ • v)‖) atTop
      (𝓝 (Real.exp (-z.re))) := by
    simpa [Complex.norm_exp, Complex.neg_re] using hlim.norm
  have hle_exp : Real.exp (-z.re) ≤ Real.exp (-(γ * c * ‖v‖ ^ 2)) :=
    le_of_tendsto_of_tendsto hnorm (tendsto_rescaled_norm_sq_majorant c γ v) hmaj
  linarith [Real.exp_le_exp.mp hle_exp]

/-- **Positivity via Laplace's method**: if `c, γ > 0` and
`f t ((Real.sqrt t)⁻¹ • v) → Complex.exp (-z)` with
`‖f t ((Real.sqrt t)⁻¹ • v)‖ ≤ (1 + c * ‖(Real.sqrt t)⁻¹ • v‖ ^ 2) ^ (-(γ * t))` eventually
for `v ≠ 0`, then `0 < z.re`. -/
theorem re_pos_of_laplaceMethod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) {f : ℕ → E → ℂ} {v : E} {z : ℂ} (hv : v ≠ 0)
    (hlim : Tendsto (fun t : ℕ ↦ f t ((Real.sqrt t)⁻¹ • v)) atTop (𝓝 (Complex.exp (-z))))
    (hmaj : ∀ᶠ t in atTop,
      ‖f t ((Real.sqrt t)⁻¹ • v)‖ ≤ (1 + c * ‖(Real.sqrt t)⁻¹ • v‖ ^ 2) ^ (-(γ * t))) :
    0 < z.re := by
  have hpos : 0 < γ * c * ‖v‖ ^ 2 :=
    mul_pos (mul_pos hγ hc) (sq_pos_of_pos (norm_pos_iff.mpr hv))
  exact hpos.trans_le (mul_norm_sq_le_re_of_laplaceMethod hlim hmaj)

/-- **Eventual integrability** in multivariate Laplace's method: if `c, γ > 0`, `f t` is
eventually `μ`-almost everywhere strongly measurable, and
`‖f t v‖ ≤ (1 + c * ‖v‖ ^ 2) ^ (-(γ * t))` holds for `μ`-almost every `v` for all large `t`,
then `f t` is `μ`-integrable for all sufficiently large `t`. -/
theorem eventually_integrable_of_laplaceMethod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) {f : ℕ → E → ℂ}
    (hf : ∀ᶠ t in atTop, AEStronglyMeasurable (f t) μ)
    (hmaj : ∀ᶠ t in atTop, ∀ᵐ v ∂μ, ‖f t v‖ ≤ (1 + c * ‖v‖ ^ 2) ^ (-(γ * t))) :
    ∀ᶠ t in atTop, Integrable (f t) μ := by
  have hdim : ∀ᶠ t : ℕ in atTop, (finrank ℝ E : ℝ) < 2 * γ * (t : ℝ) := by
    have ht : Tendsto (fun t : ℕ ↦ 2 * γ * (t : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    exact ht.eventually_gt_atTop _
  filter_upwards [hf, hmaj, hdim] with t hft ht hdimt
  have hint : Integrable (fun v : E ↦ (1 + c * ‖v‖ ^ 2) ^ (-(2 * γ * t) / 2)) μ :=
    integrable_rpow_neg_one_add_mul_norm_sq μ hc hdimt
  refine hint.mono' hft ?_
  filter_upwards [ht] with v hv
  have hexp : -(γ * (t : ℝ)) = -(2 * γ * t) / 2 := by ring
  exact hv.trans_eq (by rw [hexp])

private theorem rescaled_integral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (g : E → ℂ) (t : ℕ) :
    ∫ w : E, g ((Real.sqrt t)⁻¹ • w) ∂μ =
      (((t : ℝ) ^ ((finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * ∫ v : E, g v ∂μ := by
  rw [Measure.integral_comp_inv_smul_of_nonneg μ g (Real.sqrt_nonneg _), Complex.real_smul]
  congr 2
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg t)]
  ring_nf

/-- **Rescaled limit** in multivariate Laplace's method: if `c, γ > 0`, `f t` is eventually
`μ`-almost everywhere strongly measurable, `‖f t v‖ ≤ (1 + c * ‖v‖ ^ 2) ^ (-(γ * t))` holds
eventually for `μ`-almost every `v`, and `f t ((Real.sqrt t)⁻¹ • v) → g v` for `μ`-almost
every `v`, then `t ^ (n / 2) * ∫ v, f t v ∂μ → ∫ v, g v ∂μ` as `t → ∞`. -/
theorem tendsto_rpow_mul_integral_of_laplaceMethod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    {f : ℕ → E → ℂ} {g : E → ℂ} (hf : ∀ᶠ t in atTop, AEStronglyMeasurable (f t) μ)
    (hlim : ∀ᵐ v ∂μ, Tendsto (fun t : ℕ ↦ f t ((Real.sqrt t)⁻¹ • v)) atTop (𝓝 (g v)))
    (hmaj : ∀ᶠ t in atTop, ∀ᵐ v ∂μ, ‖f t v‖ ≤ (1 + c * ‖v‖ ^ 2) ^ (-(γ * t))) :
    Tendsto (fun t : ℕ ↦ (((t : ℝ) ^ ((finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * ∫ v, f t v ∂μ)
      atTop (𝓝 (∫ v, g v ∂μ)) := by
  set p : ℝ := (finrank ℝ E : ℝ) / 2 + 1
  have hp : 0 < p := by positivity
  have hbound_int : Integrable (fun w : E ↦ (1 + (γ * c / p) * ‖w‖ ^ 2) ^ (-p)) μ := by
    have hbase := integrable_rpow_neg_one_add_mul_norm_sq μ (c := γ * c / p) (r := 2 * p)
      (by positivity) (by simp only [p]; linarith)
    refine hbase.congr (.of_forall fun w ↦ ?_)
    have hexp : -(2 * p) / 2 = -p := by ring
    rw [hexp]
  have hmeas : ∀ᶠ t : ℕ in atTop,
      AEStronglyMeasurable (fun w : E ↦ f t ((Real.sqrt t)⁻¹ • w)) μ := by
    filter_upwards [hf, eventually_ge_atTop 1] with t hft ht
    exact hft.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul μ (inv_sqrt_natCast_ne_zero ht))
  have hp_ev : ∀ᶠ t : ℕ in atTop, p ≤ γ * (t : ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hγ).eventually_ge_atTop p
  have hdom : ∀ᶠ t : ℕ in atTop, ∀ᵐ w : E ∂μ,
      ‖f t ((Real.sqrt t)⁻¹ • w)‖ ≤ (1 + (γ * c / p) * ‖w‖ ^ 2) ^ (-p) := by
    filter_upwards [hmaj, eventually_ge_atTop 1, hp_ev] with t ht ht1 htp
    have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht1
    filter_upwards
      [(Measure.quasiMeasurePreserving_smul μ (inv_sqrt_natCast_ne_zero ht1)).ae ht] with w hw
    have hmul : c * (‖w‖ ^ 2 / t) = (γ * c * ‖w‖ ^ 2) / (γ * t) := by
      field_simp [hγ.ne', htpos.ne']
    have hcoef : (γ * c / p) * ‖w‖ ^ 2 = (γ * c * ‖w‖ ^ 2) / p := by ring
    refine hw.trans ?_
    rw [TauCeti.norm_inv_sqrt_smul_sq (Nat.cast_nonneg t) w, hmul, hcoef]
    exact rpow_neg_one_add_div_le (by positivity) hp htp
  have hconv := tendsto_integral_filter_of_dominated_convergence
    (fun w : E ↦ (1 + (γ * c / p) * ‖w‖ ^ 2) ^ (-p)) hmeas hdom hbound_int hlim
  simpa only [rescaled_integral_eq] using hconv

/-- **Positivity** in multivariate Laplace's method: if `c, γ > 0`,
`f t ((Real.sqrt t)⁻¹ • v) → Complex.exp (-B v v)` for `μ`-almost every `v`, and
`‖f t v‖ ≤ (1 + c * ‖v‖ ^ 2) ^ (-(γ * t))` holds eventually for `μ`-almost every `v`, then
`0 < (B v v).re` for every `v ≠ 0`. -/
theorem re_pos_of_laplaceMethod_of_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℂ) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    {f : ℕ → E → ℂ}
    (hlim : ∀ᵐ v ∂μ,
      Tendsto (fun t : ℕ ↦ f t ((Real.sqrt t)⁻¹ • v)) atTop (𝓝 (Complex.exp (-B v v))))
    (hmaj : ∀ᶠ t in atTop, ∀ᵐ v ∂μ, ‖f t v‖ ≤ (1 + c * ‖v‖ ^ 2) ^ (-(γ * t))) :
    ∀ v : E, v ≠ 0 → 0 < (B v v).re := by
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hmaj.and (eventually_ge_atTop 1))
  have hmaj_all : ∀ t : ℕ, ∀ᵐ v ∂μ, T ≤ t →
      ‖f t ((Real.sqrt t)⁻¹ • v)‖ ≤ (1 + c * ‖(Real.sqrt t)⁻¹ • v‖ ^ 2) ^ (-(γ * t)) := by
    intro t
    by_cases ht : T ≤ t
    · exact ((Measure.quasiMeasurePreserving_smul μ
        (inv_sqrt_natCast_ne_zero (hT t ht).2)).ae (hT t ht).1).mono fun _ hv _ ↦ hv
    · exact .of_forall fun _ hle ↦ (ht hle).elim
  have hae : ∀ᵐ v ∂μ, γ * c * ‖v‖ ^ 2 ≤ (B v v).re := by
    filter_upwards [hlim, ae_all_iff.mpr hmaj_all] with v hv_lim hv_maj
    exact mul_norm_sq_le_re_of_laplaceMethod hv_lim (eventually_atTop.mpr ⟨T, hv_maj⟩)
  have hcont_l : Continuous fun v : E ↦ γ * c * ‖v‖ ^ 2 :=
    continuous_const.mul (continuous_norm.pow 2)
  have hcont_r : Continuous fun v : E ↦ (B v v).re :=
    Complex.continuous_re.comp B.continuous_apply_self
  have hle : ∀ v : E, γ * c * ‖v‖ ^ 2 ≤ (B v v).re :=
    (Continuous.ae_le_iff_le μ hcont_l hcont_r).mp hae
  intro v hv
  exact (mul_pos (mul_pos hγ hc) (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hle v)

/-- **Non-vanishing** in multivariate Laplace's method: if `c, γ > 0`, `f t` is eventually
`μ`-almost everywhere strongly measurable, `‖f t v‖ ≤ (1 + c * ‖v‖ ^ 2) ^ (-(γ * t))` holds
eventually for `μ`-almost every `v`, and `f t ((Real.sqrt t)⁻¹ • v) → Complex.exp (-B v v)` for
`μ`-almost every `v`, then `∫ v, f t v ∂μ ≠ 0` for all sufficiently large `t`. -/
theorem eventually_integral_ne_zero_of_laplaceMethod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℂ) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    {f : ℕ → E → ℂ} (hf : ∀ᶠ t in atTop, AEStronglyMeasurable (f t) μ)
    (hlim : ∀ᵐ v ∂μ,
      Tendsto (fun t : ℕ ↦ f t ((Real.sqrt t)⁻¹ • v)) atTop (𝓝 (Complex.exp (-B v v))))
    (hmaj : ∀ᶠ t in atTop, ∀ᵐ v ∂μ, ‖f t v‖ ≤ (1 + c * ‖v‖ ^ 2) ^ (-(γ * t))) :
    ∀ᶠ t in atTop, ∫ v, f t v ∂μ ≠ 0 := by
  have hpos := re_pos_of_laplaceMethod_of_ae μ B hc hγ hlim hmaj
  have hne : ∫ v : E, Complex.exp (-B v v) ∂μ ≠ 0 := integral_cexp_neg_bilinear_ne_zero μ B hpos
  have hlim_int := tendsto_rpow_mul_integral_of_laplaceMethod μ hc hγ hf hlim hmaj
  exact (hlim_int.eventually_ne hne).mono fun t ht hzero ↦ ht (by simp [hzero])

/-- **Laplace's method in several variables**: if `c, γ > 0`, `f t` is eventually `μ`-almost
everywhere strongly measurable, `f t ((Real.sqrt t)⁻¹ • v) → Complex.exp (-B v v)` for
`μ`-almost every `v : E`, and `‖f t v‖ ≤ (1 + c * ‖v‖ ^ 2) ^ (-(γ * t))` holds eventually in `t`
for `μ`-almost every `v : E`, then `(B v v).re > 0` for all `v ≠ 0`, `f t` is eventually
`μ`-integrable, `t ^ (n / 2) * ∫ v, f t v ∂μ → ∫ v, Complex.exp (-B v v) ∂μ`, and eventually
`∫ v, f t v ∂μ ≠ 0`. -/
theorem laplaceMethod_multivariate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℂ) {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ)
    {f : ℕ → E → ℂ} (hf : ∀ᶠ t in atTop, AEStronglyMeasurable (f t) μ)
    (hlim : ∀ᵐ v ∂μ,
      Tendsto (fun t : ℕ ↦ f t ((Real.sqrt t)⁻¹ • v)) atTop (𝓝 (Complex.exp (-B v v))))
    (hmaj : ∀ᶠ t in atTop, ∀ᵐ v ∂μ, ‖f t v‖ ≤ (1 + c * ‖v‖ ^ 2) ^ (-(γ * t))) :
    (∀ v : E, v ≠ 0 → 0 < (B v v).re) ∧
      (∀ᶠ t in atTop, Integrable (f t) μ) ∧
      Tendsto (fun t : ℕ ↦ (((t : ℝ) ^ ((finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * ∫ v, f t v ∂μ)
        atTop (𝓝 (∫ v, Complex.exp (-B v v) ∂μ)) ∧
      ∀ᶠ t in atTop, ∫ v, f t v ∂μ ≠ 0 :=
  ⟨re_pos_of_laplaceMethod_of_ae μ B hc hγ hlim hmaj,
    eventually_integrable_of_laplaceMethod μ hc hγ hf hmaj,
    tendsto_rpow_mul_integral_of_laplaceMethod μ hc hγ hf hlim hmaj,
    eventually_integral_ne_zero_of_laplaceMethod μ B hc hγ hf hlim hmaj⟩

end TauCeti
