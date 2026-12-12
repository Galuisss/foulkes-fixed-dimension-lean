import Foulkes.FixedScale.BinaryGaussian

open Filter Topology Set MeasureTheory

namespace Foulkes.FixedScale

noncomputable def binaryNormalizedGaussian (t : ℝ) : ℝ := Real.exp (-(1/2 : ℝ)*t^2)

private theorem binaryNormalizedGaussian_integrable : Integrable binaryNormalizedGaussian :=
  integrable_exp_neg_mul_sq (by norm_num)

private theorem binaryNormalizedGaussian_central_lower {T : ℝ} (hT : 1 ≤ T) :
    2*Real.exp (-(1/2 : ℝ)) ≤ ∫ t in -T..T, binaryNormalizedGaussian t := by
  have hL : (∫ _ in (-1 : ℝ)..1, Real.exp (-(1/2 : ℝ))) ≤ ∫ t in (-1 : ℝ)..1, binaryNormalizedGaussian t := by
    apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const binaryNormalizedGaussian_integrable.intervalIntegrable
    intro t ht
    unfold binaryNormalizedGaussian
    apply Real.exp_le_exp.mpr
    have ht₂ : t^2 ≤ (1 : ℝ)^2 := by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) 2
    linarith only [ht₂]
  have hG : (∫ t in (-1 : ℝ)..1, binaryNormalizedGaussian t) ≤ ∫ t in -T..T, binaryNormalizedGaussian t :=
    intervalIntegral.integral_mono_interval (neg_le_neg hT) (by norm_num) hT
      (Eventually.of_forall (fun _ ↦ (Real.exp_pos _).le)) binaryNormalizedGaussian_integrable.intervalIntegrable
  have he : (∫ _ in (-1 : ℝ)..1, Real.exp (-(1/2 : ℝ))) = 2*Real.exp (-(1/2 : ℝ)) := by
    rw [intervalIntegral.integral_const,smul_eq_mul]
    norm_num
  exact (le_of_eq he.symm).trans (hL.trans hG)

/-- In normalized positive-saddle coordinates, a uniformly small
relative Gaussian error with a first-moment envelope preserves the
strict positive mass of the local contour. -/
theorem binaryPositiveGaussianIntegral_robust (R : ℝ) (hR : 0 ≤ R) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {T N ε : ℝ} {f : ℝ → ℝ},
      1 ≤ T → 0 ≤ N → 0 ≤ ε → ε ≤ ε₀ →
      IntervalIntegrable f volume (-T) T →
      (∀ t ∈ Icc (-T) T, |f t-N*binaryNormalizedGaussian t| ≤
        N*ε*((1+R*|t|)*binaryNormalizedGaussian t)) →
      N*Real.exp (-(1/2 : ℝ)) ≤ ∫ t in -T..T, f t := by
  let E (t : ℝ) := (1+R*|t|)*binaryNormalizedGaussian t
  have hE₀ (t : ℝ) : 0 ≤ E t := by unfold E binaryNormalizedGaussian; positivity
  have hE : Integrable E := by
    have h := (integrable_mul_exp_neg_mul_sq (show (0 : ℝ) < 1/2 by norm_num)).norm
    have h' : Integrable (fun t : ℝ ↦ |t| *binaryNormalizedGaussian t) := by
      simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_pos _).le,binaryNormalizedGaussian] using h
    have hh := binaryNormalizedGaussian_integrable.add (h'.const_mul R)
    refine hh.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp [E]
    ring
  let I := ∫ t : ℝ, E t
  have hI : 0 ≤ I := integral_nonneg hE₀
  let e₀ := Real.exp (-(1/2 : ℝ))
  let ε₀ := e₀/(1+I)
  have he₀ : 0 < e₀ := Real.exp_pos _
  refine ⟨ε₀,by unfold ε₀; positivity,?_⟩
  intro T N ε f hT hN hε hSmall hf hbound
  have horder : -T ≤ T := by linarith only [hT]
  have hEint : (∫ t in -T..T, E t) ≤ I := by
    rw [intervalIntegral.integral_of_le horder]
    exact setIntegral_le_integral hE (Eventually.of_forall hE₀)
  have hεI : ε*I ≤ e₀ := by
    have h₁ := mul_le_mul_of_nonneg_right hSmall hI
    have h₂ := mul_le_mul_of_nonneg_left (show I ≤ 1+I by linarith) (show 0 ≤ ε₀ by positivity)
    exact h₁.trans (h₂.trans_eq (by unfold ε₀; field_simp))
  have hLower (t : ℝ) (ht : t ∈ Icc (-T) T) :
      N*binaryNormalizedGaussian t-(N*ε)*E t ≤ f t := by
    have h := (abs_le.mp (hbound t ht)).1
    dsimp [E]
    linarith only [h]
  have hI₁ := (binaryNormalizedGaussian_integrable.const_mul N).intervalIntegrable (a := -T) (b := T)
  have hI₂ := (hE.const_mul (N*ε)).intervalIntegrable (a := -T) (b := T)
  have hL := intervalIntegral.integral_mono_on horder (hI₁.sub hI₂) hf hLower
  rw [intervalIntegral.integral_sub hI₁ hI₂,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hL
  have hG' := mul_le_mul_of_nonneg_left (binaryNormalizedGaussian_central_lower hT) hN
  have hE' := (mul_le_mul_of_nonneg_left hEint (mul_nonneg hN hε)).trans
    (show (N*ε)*I ≤ N*e₀ by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hεI hN)
  change N*e₀ ≤ _
  linarith only [hL,hG',hE']

/-- A central positive-saddle contour with physical variance V is
bounded below by its positive amplitude times V⁻¹ᐟ². -/
theorem binaryPositiveSaddleIntegral_lower (R : ℝ) (hR : 0 ≤ R) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {V β H N ε : ℝ} {f : ℝ → ℝ},
      0 < V → 0 ≤ β → 0 ≤ N → 0 ≤ ε → ε ≤ ε₀ →
      1/Real.sqrt V ≤ H → 1/Real.sqrt V ≤ R*β → Continuous f →
      (∀ t ∈ Icc (-H) H, |f t-N*β*Real.exp (-(V*t^2/2))| ≤
        N*ε*(β+|t|)*Real.exp (-(V*t^2/2))) →
      N*β*Real.exp (-(1/2 : ℝ))/Real.sqrt V ≤ ∫ t in -H..H, f t := by
  obtain ⟨ε₀,hε₀,h⟩ := binaryPositiveGaussianIntegral_robust R hR
  refine ⟨ε₀,hε₀,?_⟩
  intro V β H N ε f hV hβ hN hε hε' hH hRB hf hF
  let ρ := 1/Real.sqrt V
  let T := H/ρ
  have hs := Real.sqrt_pos.mpr hV
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hT : 1 ≤ T := (le_div_iff₀ hρ).2 (by simpa only [one_mul] using hH)
  have hTρ : T*ρ = H := (div_mul_cancel₀ H hρ.ne')
  have hnegTρ : (-T)*ρ = -H := by rw [neg_mul,hTρ]
  have hBound (t : ℝ) (ht : t ∈ Icc (-T) T) :
      |f (t*ρ)-(N*β)*binaryNormalizedGaussian t| ≤
        (N*β)*ε*((1+R*|t|)*binaryNormalizedGaussian t) := by
    have ht' : t*ρ ∈ Icc (-H) H := by
      rw [← hnegTρ,← hTρ]
      exact ⟨mul_le_mul_of_nonneg_right ht.1 hρ.le,mul_le_mul_of_nonneg_right ht.2 hρ.le⟩
    have hGauss : Real.exp (-(V*(t*ρ)^2/2)) = binaryNormalizedGaussian t := by
      unfold binaryNormalizedGaussian ρ
      congr 1
      rw [mul_pow,div_pow,one_pow,Real.sq_sqrt hV.le]
      field_simp [hV.ne']
    have hAmp : β+|t*ρ| ≤ β*(1+R*|t|) := by
      rw [abs_mul,abs_of_nonneg hρ.le]
      nlinarith only [mul_le_mul_of_nonneg_left hRB (abs_nonneg t)]
    have hF' := hF (t*ρ) ht'
    rw [hGauss] at hF'
    refine hF'.trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAmp (by positivity))
      (Real.exp_pos _).le).trans_eq (by unfold binaryNormalizedGaussian; ring)
  have hI : IntervalIntegrable (fun t ↦ f (t*ρ)) volume (-T) T := by
    have hC : Continuous (fun t : ℝ ↦ f (t*ρ)) := by fun_prop
    exact hC.intervalIntegrable _ _
  have hPos := h hT (mul_nonneg hN hβ) hε hε' hI hBound
  rw [intervalIntegral.integral_comp_mul_right f hρ.ne',hnegTρ,hTρ,smul_eq_mul] at hPos
  have hh := mul_le_mul_of_nonneg_left hPos hρ.le
  rw [← mul_assoc ρ ρ⁻¹,mul_inv_cancel₀ hρ.ne',one_mul] at hh
  exact (show N*β*Real.exp (-(1/2 : ℝ))/Real.sqrt V =
    ρ*((N*β)*Real.exp (-(1/2 : ℝ))) by unfold ρ; ring).trans_le hh

end Foulkes.FixedScale
