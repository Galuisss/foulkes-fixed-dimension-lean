import Foulkes.FixedScale.BinaryLocalGaussianIntegral

open Filter Topology Set MeasureTheory

namespace Foulkes.FixedScale

private noncomputable def squaredGaussian (t : ℝ) : ℝ := t^2*binaryNormalizedGaussian t

private theorem squaredGaussian_nonneg (t : ℝ) : 0 ≤ squaredGaussian t := by
  unfold squaredGaussian binaryNormalizedGaussian
  positivity

private theorem squaredGaussian_integrable : Integrable squaredGaussian := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1/2 : ℝ)) (s := 2) (by norm_num) (by norm_num)
  change Integrable (fun t : ℝ ↦ t^2*Real.exp (-(1/2 : ℝ)*t^2))
  simpa only [Real.rpow_two] using h

private theorem squaredGaussian_tail_tendsto_zero :
    Tendsto (fun T : ℝ ↦ ∫ t in (Ioc (-T) T)ᶜ, squaredGaussian t) atTop (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral squaredGaussian_integrable tendsto_neg_atTop_atBot tendsto_id
  have hc : Tendsto (fun _ : ℝ ↦ ∫ t : ℝ, squaredGaussian t) atTop
      (𝓝 (∫ t : ℝ, squaredGaussian t)) := tendsto_const_nhds
  have hh := hc.sub h
  simp only [sub_self] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [setIntegral_compl measurableSet_Ioc squaredGaussian_integrable,
    ← intervalIntegral.integral_of_le (by linarith only [hT] : -T ≤ T)]
  rfl

private noncomputable def sineGaussian (u t : ℝ) : ℝ := t*Real.sin (u*t)*binaryNormalizedGaussian t

private theorem abs_sineGaussian_le {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    |sineGaussian u t| ≤ u*squaredGaussian t := by
  have hs : |Real.sin (u*t)| ≤ |u*t| := Real.abs_sin_le_abs
  rw [abs_mul,abs_of_nonneg hu] at hs
  unfold sineGaussian squaredGaussian
  rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ binaryNormalizedGaussian t from (Real.exp_pos _).le)]
  calc
    _ ≤ (|t| * (u*|t|))*binaryNormalizedGaussian t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (abs_nonneg t)) (Real.exp_pos _).le
    _ = _ := by rw [← sq_abs t]; ring

private theorem sineGaussian_integrable {u : ℝ} (hu : 0 ≤ u) : Integrable (sineGaussian u) := by
  refine Integrable.mono' (squaredGaussian_integrable.const_mul u) ?_
    (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using abs_sineGaussian_le hu x)
  unfold sineGaussian binaryNormalizedGaussian
  fun_prop

/-- In normalized zero-tilt coordinates a bounded sine frequency has
uniform positive linear mass even after truncation and a small
quadratically dominated error. -/
theorem binaryZeroGaussianIntegral_robust (B : ℝ) :
    ∃ T₀ ε₀ c : ℝ, 1 ≤ T₀ ∧ 0 < ε₀ ∧ 0 < c ∧
      ∀ {T N u ε : ℝ} {f : ℝ → ℝ}, T₀ ≤ T → 0 ≤ N → 0 ≤ u → u^2 ≤ B/2 →
      0 ≤ ε → ε ≤ ε₀ → IntervalIntegrable f volume (-T) T →
      (∀ t ∈ Icc (-T) T, |f t-N*(t*Real.sin (u*t)*binaryNormalizedGaussian t)| ≤
        N*ε*u*(t^2*binaryNormalizedGaussian t)) →
      c*N*u ≤ ∫ t in -T..T, f t := by
  let c := Real.sqrt (Real.pi/(1/2 : ℝ))*Real.exp (-B/4)
  have hc : 0 < c := by unfold c; positivity
  have htEv := squaredGaussian_tail_tendsto_zero.eventually (eventually_lt_nhds (show 0 < c/4 by positivity))
  obtain ⟨T₁,hT₁⟩ := eventually_atTop.1 htEv
  let T₀ := max T₁ 1
  let I := ∫ t : ℝ, squaredGaussian t
  have hI : 0 ≤ I := integral_nonneg squaredGaussian_nonneg
  let ε₀ := c/(4*(1+I))
  refine ⟨T₀,ε₀,c/2,le_max_right _ _,by unfold ε₀; positivity,by positivity,?_⟩
  intro T N u ε f hT hN hu huB hε hε₀ hf hpoint
  have hTall : 1 ≤ T := (le_max_right T₁ (1 : ℝ)).trans hT
  have horder : -T ≤ T := by linarith only [hTall]
  have hTail := hT₁ T ((le_max_left T₁ (1 : ℝ)).trans hT)
  have hG := sineGaussian_integrable hu
  have hFull : c*u ≤ ∫ t : ℝ, sineGaussian u t := by
    have h := (integral_sin_linear_gaussian_bounds (B := B) (by norm_num : 0 < (1/2 : ℝ)) hu
      (by linarith only [huB])).1
    change _ ≤ (∫ t : ℝ, sineGaussian u t) at h
    refine (le_of_eq ?_).trans h
    unfold c
    norm_num
    ring
  have hTailG : (∫ t in (Ioc (-T) T)ᶜ, sineGaussian u t) ≤ u*(c/4) := by
    have h_ae : ∀ᵐ t ∂(volume.restrict (Ioc (-T) T)ᶜ), sineGaussian u t ≤ u*squaredGaussian t :=
      Eventually.of_forall fun t ↦ (le_abs_self _).trans (abs_sineGaussian_le hu t)
    have hh := integral_mono_ae hG.integrableOn (squaredGaussian_integrable.const_mul u).integrableOn h_ae
    rw [integral_const_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hTail.le hu)
  rw [← integral_add_compl measurableSet_Ioc hG,← intervalIntegral.integral_of_le horder] at hFull
  have hCentral : (3*c/4)*u ≤ ∫ t in -T..T, sineGaussian u t := by
    linarith only [hFull,hTailG]
  have hEI : (∫ t in -T..T, squaredGaussian t) ≤ I := by
    rw [intervalIntegral.integral_of_le horder]
    exact setIntegral_le_integral squaredGaussian_integrable (Eventually.of_forall squaredGaussian_nonneg)
  have hεI : ε*I ≤ c/4 := by
    have hh := mul_le_mul_of_nonneg_left (show I ≤ 1+I by linarith) (show 0 ≤ ε₀ by positivity)
    exact (mul_le_mul_of_nonneg_right hε₀ hI).trans (hh.trans_eq (by unfold ε₀; field_simp))
  have hMono (t : ℝ) (ht : t ∈ Icc (-T) T) :
      N*sineGaussian u t-(N*ε*u)*squaredGaussian t ≤ f t := by
    have hh := (abs_le.mp (hpoint t ht)).1
    unfold sineGaussian squaredGaussian
    linarith only [hh]
  have hI₁ := (hG.const_mul N).intervalIntegrable (a := -T) (b := T)
  have hI₂ := (squaredGaussian_integrable.const_mul (N*ε*u)).intervalIntegrable (a := -T) (b := T)
  have hL := intervalIntegral.integral_mono_on horder (hI₁.sub hI₂) hf hMono
  rw [intervalIntegral.integral_sub hI₁ hI₂,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hL
  have hE' := (mul_le_mul_of_nonneg_left hEI (by positivity : 0 ≤ N*ε*u)).trans
    (show (N*ε*u)*I ≤ N*u*(c/4) by
      have hh := mul_le_mul_of_nonneg_left hεI (mul_nonneg hN hu)
      linarith only [hh])
  linarith only [hL,hE',mul_le_mul_of_nonneg_left hCentral hN]

/-- In the original angular coordinates the zero-tilt central
integral has order u V⁻³ᐟ² with a uniform lower constant over bounded
normalized frequencies. -/
theorem binaryZeroSaddleIntegral_lower (B : ℝ) :
    ∃ T₀ ε₀ c : ℝ, 1 ≤ T₀ ∧ 0 < ε₀ ∧ 0 < c ∧
      ∀ {V H N u ε : ℝ} {f : ℝ → ℝ}, 0 < V → 0 ≤ N → 0 ≤ u → u^2 ≤ (B/2)*V →
      0 ≤ ε → ε ≤ ε₀ → T₀/Real.sqrt V ≤ H → Continuous f →
      (∀ θ ∈ Icc (-H) H, |f θ-N*(θ*Real.sin (u*θ)*Real.exp (-(V*θ^2/2)))| ≤
        N*ε*u*θ^2*Real.exp (-(V*θ^2/2))) →
      c*N*u/(Real.sqrt V)^3 ≤ ∫ θ in -H..H, f θ := by
  obtain ⟨T₀,ε₀,c,hT₀,hε₀,hc,h⟩ := binaryZeroGaussianIntegral_robust B
  refine ⟨T₀,ε₀,c,hT₀,hε₀,hc,?_⟩
  intro V H N u ε f hV hN hu huB hε hε' hH hf hF
  let ρ := 1/Real.sqrt V
  let T := H/ρ
  let v := u*ρ
  let n := N*ρ
  have hs := Real.sqrt_pos.mpr hV
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hT : T₀ ≤ T := (le_div_iff₀ hρ).2 (by unfold ρ; rw [mul_one_div]; exact hH)
  have hTρ : T*ρ = H := div_mul_cancel₀ H hρ.ne'
  have hnegTρ : (-T)*ρ = -H := by rw [neg_mul,hTρ]
  have hrho : ρ^2 = 1/V := by unfold ρ; rw [div_pow,one_pow,Real.sq_sqrt hV.le]
  have hvB : v^2 ≤ B/2 := by
    unfold v
    rw [mul_pow,hrho,mul_one_div]
    exact (div_le_iff₀ hV).2 huB
  have hBound (t : ℝ) (ht : t ∈ Icc (-T) T) :
      |f (t*ρ)-n*(t*Real.sin (v*t)*binaryNormalizedGaussian t)| ≤
        n*ε*v*(t^2*binaryNormalizedGaussian t) := by
    have ht' : t*ρ ∈ Icc (-H) H := by
      rw [← hnegTρ,← hTρ]
      exact ⟨mul_le_mul_of_nonneg_right ht.1 hρ.le,mul_le_mul_of_nonneg_right ht.2 hρ.le⟩
    have hGauss : Real.exp (-(V*(t*ρ)^2/2)) = binaryNormalizedGaussian t := by
      unfold binaryNormalizedGaussian
      congr 1
      rw [mul_pow,hrho]
      field_simp [hV.ne']
    have hF' := hF (t*ρ) ht'
    rw [hGauss,show u*(t*ρ) = v*t by unfold v; ring] at hF'
    convert hF' using 1 <;> unfold n v <;> ring
  have hI : IntervalIntegrable (fun t ↦ f (t*ρ)) volume (-T) T := by
    have hC : Continuous (fun t : ℝ ↦ f (t*ρ)) := by fun_prop
    exact hC.intervalIntegrable _ _
  have hPos := h hT (show 0 ≤ n by unfold n; positivity) (show 0 ≤ v by unfold v; positivity) hvB hε hε' hI hBound
  rw [intervalIntegral.integral_comp_mul_right f hρ.ne',hnegTρ,hTρ,smul_eq_mul] at hPos
  have hh := mul_le_mul_of_nonneg_left hPos hρ.le
  rw [← mul_assoc ρ ρ⁻¹,mul_inv_cancel₀ hρ.ne',one_mul] at hh
  refine (show c*N*u/(Real.sqrt V)^3 = ρ*(c*n*v) by unfold n v ρ; ring).trans_le hh

end Foulkes.FixedScale
