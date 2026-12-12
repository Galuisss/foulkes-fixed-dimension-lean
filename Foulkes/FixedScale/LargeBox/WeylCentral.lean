import Foulkes.FixedScale.LargeBox.WeylEnvelope

namespace Foulkes.FixedScale.LargeBox
open Finset Real MeasureTheory Filter Topology
noncomputable section

theorem anisotropic_with_constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {c B : ℝ} (hc : 0 < c) (hB : 0 < B)
    (L : ℕ → E →ₗ[ℝ] E) (hL : ∀ᶠ t in atTop, (L t).det ≠ 0)
    {f : ℕ → E → ℂ} {g : E → ℂ} (hf : ∀ᶠ t in atTop, AEStronglyMeasurable (f t) μ)
    (hlim : ∀ᵐ v ∂μ, Tendsto (fun t => f t (L t v)) atTop (𝓝 (g v)))
    (hmaj : ∀ᶠ t in atTop, ∀ᵐ v ∂μ, ‖f t (L t v)‖ ≤ B*exp (-(c*‖v‖^2))) :
    Tendsto (fun t => (|((L t).det)⁻¹|:ℝ) • ∫ v, f t v ∂μ) atTop (𝓝 (∫ v,g v ∂μ)) := by
  have hm : ∀ᶠ t in atTop, ∀ᵐ v ∂μ, ‖B⁻¹ • f t (L t v)‖ ≤ exp (-(c*‖v‖^2)) := by
    filter_upwards [hmaj] with t ht
    filter_upwards [ht] with v hv
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hB),inv_mul_le_iff₀ hB]
    exact hv
  have hl := tendsto_anisotropic_integral μ hc L hL
    (f:=fun t v => B⁻¹ • f t v) (g:=fun v => B⁻¹ • g v)
    (hf.mono fun _ ht => ht.const_smul B⁻¹)
    (hlim.mono fun _ ht => tendsto_const_nhds.smul ht) hm
  have he := (tendsto_const_nhds (x:=B)).smul hl
  simp only [integral_smul,smul_inv_smul₀ hB.ne',smul_comm B (_ : ℝ)] at he
  exact he

variable {r : ℕ} {s : CaseSequence r} {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)} {A : ℝ}

theorem Separated.eventually_narrow (hs : Separated Z) :
    ∀ᶠ t in atTop, (Z t).narrow := by
  simp only [Saddle.narrow,eventually_all]
  exact fun i j hij => (hs i j hij).eventually (ge_mem_nhds zero_lt_one)

def Saddle.centralMass {n d : ℕ} {x : Configuration r} (z : Saddle x n d) :=
  (∏ i, z.sizes i) • ∫ v, z.pulse v

theorem central_limit (h : ∀ᶠ t in atTop, (Z t).Regular A) (hg : Growing Z)
    (hs : Separated Z) {q : Phases r → ℝ}
    (hq : ∀ v, Tendsto (fun t => (Z t).halfForm v) atTop (𝓝 (q v))) :
    Tendsto (fun t => (Z t).centralMass) atTop (𝓝 (Complex.ofReal (∫ v,exp (-q v)))) := by
  have hA := h.exists.choose_spec.one
  have hlim (v : Phases r) : Tendsto (fun t => (Z t).pulse ((Z t).scale v)) atTop
      (𝓝 (Complex.ofReal (exp (-q v)))) := by
    simpa only [Saddle.pulse,mul_one] using
      (kernel_limit Z h hg v (hq v)).mul (phase_limit h hg hs v)
  have hl := anisotropic_with_constant (E:=Phases r) volume
    (half_pos (Saddle.damping_pos (r:=r) hA)) (B:=Saddle.costBound r A) (exp_pos _)
    (fun t => (Z t).scale) (Eventually.of_forall fun t => (Z t).scale_det_pos.ne')
    (f:=fun t => (Z t).pulse) (g:=fun v => Complex.ofReal (exp (-q v)))
    (Eventually.of_forall fun t => (Z t).pulse_measurable)
    (Eventually.of_forall hlim) ((h.and hs.eventually_narrow).mono fun t ht =>
      Eventually.of_forall fun v => (Z t).pulse_bound ht.1 ht.2 v)
  rw [integral_complex_ofReal] at hl
  exact hl.congr fun t => by
    rw [abs_of_pos (inv_pos.mpr (Z t).scale_det_pos),(Z t).scale_det,inv_inv,Saddle.centralMass]

end
end Foulkes.FixedScale.LargeBox
