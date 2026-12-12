import Foulkes.TauCeti.Analysis.Multivariate

namespace Foulkes.FixedScale.LargeBox
open Filter Topology MeasureTheory Module
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem anisotropic_integral {L : E →ₗ[ℝ] E} (hL : L.det ≠ 0)
    {f : E → ℂ} (hf : AEStronglyMeasurable f μ) :
    ∫ v, f (L v) ∂μ = (|(L.det)⁻¹|:ℝ) • ∫ v, f v ∂μ := by
  have hq := Measure.LinearMap.quasiMeasurePreserving μ L hL
  rw [← integral_map hq.aemeasurable (hf.mono_ac hq.absolutelyContinuous),
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ hL,integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _)]

/-- A different invertible change of coordinates may be used at each
index. The physical scales and the index of the sequence are independent. -/
theorem tendsto_anisotropic_integral {c : ℝ} (hc : 0 < c)
    (L : ℕ → E →ₗ[ℝ] E) (hL : ∀ᶠ t in atTop, (L t).det ≠ 0)
    {f : ℕ → E → ℂ} {g : E → ℂ} (hf : ∀ᶠ t in atTop, AEStronglyMeasurable (f t) μ)
    (hlim : ∀ᵐ v ∂μ, Tendsto (fun t => f t (L t v)) atTop (𝓝 (g v)))
    (hmaj : ∀ᶠ t in atTop, ∀ᵐ v ∂μ, ‖f t (L t v)‖ ≤ Real.exp (-(c*‖v‖^2))) :
    Tendsto (fun t => (|((L t).det)⁻¹|:ℝ) • ∫ v, f t v ∂μ) atTop (𝓝 (∫ v,g v ∂μ)) := by
  let H (t : ℕ) (v : E) := f t (L t (Real.sqrt t • v))
  have h₁ : ∀ᶠ t in atTop, AEStronglyMeasurable (H t) μ := by
    filter_upwards [hf,hL,eventually_ge_atTop 1] with t hft hLt ht
    have hs := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht : (0:ℝ) < t)).ne'
    exact (hft.comp_quasiMeasurePreserving (Measure.LinearMap.quasiMeasurePreserving μ (L t) hLt)
      ).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_smul μ hs)
  have h₂ : ∀ᵐ v ∂μ, Tendsto (fun t => H t ((Real.sqrt t)⁻¹ • v)) atTop (𝓝 (g v)) := by
    filter_upwards [hlim] with v hv
    apply hv.congr'
    filter_upwards [eventually_ge_atTop 1] with t ht
    have hs := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht : (0:ℝ) < t)).ne'
    simp [H,smul_inv_smul₀ hs]
  have h₃ : ∀ᶠ t in atTop, ∀ᵐ v ∂μ, ‖H t v‖ ≤ (1+c*‖v‖^2)^(-(1*(t:ℝ))) := by
    filter_upwards [hmaj,eventually_ge_atTop 1] with t ht ht'
    have hs := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht' : (0:ℝ) < t)).ne'
    filter_upwards [(Measure.quasiMeasurePreserving_smul μ hs).ae ht] with v hv
    refine hv.trans ?_
    rw [TauCeti.norm_sqrt_smul_sq (Nat.cast_nonneg t) v,Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.mpr
    have hh : Real.log (1+c*‖v‖^2) ≤ c*‖v‖^2 := by
      linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+c*‖v‖^2)]
    linarith only [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) t)]
  have ht := TauCeti.tendsto_rpow_mul_integral_of_laplaceMethod μ hc zero_lt_one h₁ h₂ h₃
  apply ht.congr'
  filter_upwards [hf,hL,eventually_ge_atTop 1] with t hft hLt ht'
  have hs := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ht' : (0:ℝ) < t)).ne'
  have he : ∫ v, H t ((Real.sqrt t)⁻¹ • v) ∂μ =
      (((t : ℝ) ^ ((finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) * ∫ v, H t v ∂μ := by
    rw [Measure.integral_comp_inv_smul_of_nonneg μ (H t) (Real.sqrt_nonneg _), Complex.real_smul]
    congr 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg t)]
    ring_nf
  rw [← he,← anisotropic_integral μ hLt hft]
  simp [H,smul_inv_smul₀ hs]

end
end Foulkes.FixedScale.LargeBox
