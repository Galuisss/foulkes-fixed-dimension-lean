import Foulkes.FixedScale.BinaryComplexStrip

open Set Filter Topology

namespace Foulkes.FixedScale

noncomputable def sinhExpTail (w : ℂ) : ℂ := Complex.exp (-2*w)

private theorem norm_sinhExpTail (w : ℂ) : ‖sinhExpTail w‖ = Real.exp (-2*w.re) := by
  simp [sinhExpTail,Complex.norm_exp,Complex.mul_re]

private theorem sinhExpTail_ne_one {w : ℂ} (hRe : 0 < w.re) : sinhExpTail w ≠ 1 := by
  intro he
  have h := congrArg norm he
  rw [norm_sinhExpTail,norm_one] at h
  exact (Real.exp_lt_one_iff.mpr (by linarith)).ne h

private theorem coth_eq_sinhExpTail {w : ℂ} (hRe : 0 < w.re) :
    Complex.cosh w/Complex.sinh w = (1+sinhExpTail w)/(1-sinhExpTail w) := by
  have hn : 1-sinhExpTail w ≠ 0 := sub_ne_zero.mpr (sinhExpTail_ne_one hRe).symm
  have he : Complex.exp w*sinhExpTail w = Complex.exp (-w) := by
    unfold sinhExpTail
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [Complex.cosh,Complex.sinh, ← he, ← mul_one_sub, ← mul_one_add]
  field_simp [Complex.exp_ne_zero]

theorem logNormalizedSinh_deriv_eq_exp_tail {w : ℂ} (hRe : 0 < w.re) (hIm : |w.im| < 1) :
    deriv logNormalizedSinh w = 1+2*sinhExpTail w/(1-sinhExpTail w)-w⁻¹ := by
  rw [deriv_logNormalizedSinh_eq_coth_sub_inv hRe (normalizedSinh_mem_slitPlane_half_strip hRe.le hIm),
    coth_eq_sinhExpTail hRe]
  have hn : 1-sinhExpTail w ≠ 0 := sub_ne_zero.mpr (sinhExpTail_ne_one hRe).symm
  field_simp
  ring

private theorem hasDerivAt_sinhExpTail (w : ℂ) :
    HasDerivAt sinhExpTail (-2*sinhExpTail w) w := by
  have h := ((hasDerivAt_id w).const_mul (-2 : ℂ)).cexp
  change HasDerivAt sinhExpTail _ w at h
  simpa only [sinhExpTail,id_eq,mul_one,one_mul,mul_comm (-2 : ℂ)] using h

private theorem eventually_sinh_strip {w : ℂ} (hRe : 0 < w.re) (hIm : |w.im| < 1) :
    ∀ᶠ v in 𝓝 w, 0 < v.re ∧ |v.im| < 1 :=
  ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)).mem_nhds ⟨hRe,hIm⟩

theorem logNormalizedSinh_second_eq_exp_tail {w : ℂ} (hRe : 0 < w.re) (hIm : |w.im| < 1) :
    deriv (deriv logNormalizedSinh) w = 1/w^2 - 4*sinhExpTail w/(1-sinhExpTail w)^2 := by
  have hn : 1-sinhExpTail w ≠ 0 := sub_ne_zero.mpr (sinhExpTail_ne_one hRe).symm
  have hw : w ≠ 0 := fun h ↦ by simp [h] at hRe
  have hq := hasDerivAt_sinhExpTail w
  have hd := (hasDerivAt_const w (1 : ℂ)).sub hq
  have hf := (((hasDerivAt_const w (1 : ℂ)).add ((hq.const_mul 2).div hd hn)).sub (hasDerivAt_inv hw))
  have he : deriv logNormalizedSinh =ᶠ[𝓝 w]
      fun z ↦ 1+2*sinhExpTail z/(1-sinhExpTail z)-z⁻¹ :=
    (eventually_sinh_strip hRe hIm).mono (fun z hz ↦ logNormalizedSinh_deriv_eq_exp_tail hz.1 hz.2)
  rw [he.deriv_eq]
  have hderiv : HasDerivAt (fun z ↦ 1+2*sinhExpTail z/(1-sinhExpTail z)-z⁻¹) _ w := hf
  rw [hderiv.deriv]
  simp only [Pi.sub_apply,zero_sub,sub_neg_eq_add,one_div]
  ring

theorem logNormalizedSinh_third_eq_exp_tail {w : ℂ} (hRe : 0 < w.re) (hIm : |w.im| < 1) :
    deriv (deriv (deriv logNormalizedSinh)) w =
      8*sinhExpTail w*(1+sinhExpTail w)/(1-sinhExpTail w)^3 - 2/w^3 := by
  have hn : 1-sinhExpTail w ≠ 0 := sub_ne_zero.mpr (sinhExpTail_ne_one hRe).symm
  have hw : w ≠ 0 := fun h ↦ by simp [h] at hRe
  have hq := hasDerivAt_sinhExpTail w
  have hd := ((hasDerivAt_const w (1 : ℂ)).sub hq).pow 2
  have hInv := (hasDerivAt_inv hw).pow 2
  have hf := hInv.sub ((hq.const_mul 4).div hd (pow_ne_zero _ hn))
  have he : deriv (deriv logNormalizedSinh) =ᶠ[𝓝 w]
      fun z ↦ 1/z^2 - 4*sinhExpTail z/(1-sinhExpTail z)^2 :=
    (eventually_sinh_strip hRe hIm).mono (fun z hz ↦ logNormalizedSinh_second_eq_exp_tail hz.1 hz.2)
  have he' : (fun z : ℂ ↦ 1/z^2 - 4*sinhExpTail z/(1-sinhExpTail z)^2) =
      (fun z ↦ z⁻¹^2 - 4*sinhExpTail z/(1-sinhExpTail z)^2) := by
    funext z
    simp only [inv_pow,one_div]
  rw [he.deriv_eq,he']
  have hderiv : HasDerivAt (fun z ↦ z⁻¹^2 - 4*sinhExpTail z/(1-sinhExpTail z)^2) _ w := hf
  rw [hderiv.deriv]
  simp only [Pi.pow_apply,Pi.sub_apply,zero_sub,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp [hw,hn]
  ring

private theorem norm_sinhExpTail_le_half {w : ℂ} (hRe : 1 ≤ w.re) : ‖sinhExpTail w‖ ≤ 1/2 := by
  rw [norm_sinhExpTail]
  calc
    _ ≤ Real.exp (-(2 : ℝ)) := Real.exp_le_exp.mpr (by linarith only [hRe])
    _ ≤ _ := by
      rw [Real.exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) ((by norm_num : (2 : ℝ) ≤ 2+1).trans (Real.add_one_le_exp 2))

private theorem norm_one_sub_sinhExpTail_lower {w : ℂ} (hRe : 1 ≤ w.re) :
    (1 : ℝ)/2 ≤ ‖1-sinhExpTail w‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (sinhExpTail w)
  rw [norm_one] at h
  linarith only [h,norm_sinhExpTail_le_half hRe]

private theorem re_pow_mul_norm_sinhExpTail_le {w : ℂ} (hRe : 0 ≤ w.re) (k : ℕ) :
    w.re^k*‖sinhExpTail w‖ ≤ (k.factorial : ℝ)/2^k := by
  have h := Real.pow_div_factorial_le_exp (2*w.re) (by positivity) k
  rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k),mul_pow] at h
  rw [norm_sinhExpTail,neg_mul,Real.exp_neg,← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity : 0 < (2 : ℝ)^k)).2
  linarith only [h]

/-- The logarithmic Hessian decays quadratically on the unbounded part
of the strip. -/
theorem logNormalizedSinh_second_norm_le {w : ℂ} (hRe : 1 ≤ w.re) (hIm : |w.im| < 1) :
    ‖deriv (deriv logNormalizedSinh) w‖ ≤ 9/w.re^2 := by
  rw [logNormalizedSinh_second_eq_exp_tail (by linarith only [hRe]) hIm]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_div,norm_one,norm_mul,norm_pow]
  rw [show ‖(4 : ℂ)‖ = 4 by norm_num]
  have hRe₀ : 0 < w.re := by linarith only [hRe]
  have hden := norm_one_sub_sinhExpTail_lower hRe
  have hterm₁ : 1/‖w‖^2 ≤ 1/w.re^2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hRe₀.le (Complex.re_le_norm w) 2)
  have hterm₂ : 4*‖sinhExpTail w‖/‖1-sinhExpTail w‖^2 ≤ 8/w.re^2 := by
    have h := div_le_div_of_nonneg_left (show 0 ≤ 4*‖sinhExpTail w‖ by positivity)
      (by norm_num : 0 < ((1 : ℝ)/2)^2) (pow_le_pow_left₀ (by norm_num) hden 2)
    apply h.trans
    have he := re_pow_mul_norm_sinhExpTail_le hRe₀.le 2
    norm_num at he
    apply (le_div_iff₀ (by positivity : 0 < w.re^2)).2
    norm_num
    nlinarith only [he]
  calc
    _ ≤ 1/w.re^2+8/w.re^2 := add_le_add hterm₁ hterm₂
    _ = _ := by ring

/-- The third logarithmic derivative decays cubically on the
unbounded part of the strip. -/
theorem logNormalizedSinh_third_norm_le {w : ℂ} (hRe : 1 ≤ w.re) (hIm : |w.im| < 1) :
    ‖deriv (deriv (deriv logNormalizedSinh)) w‖ ≤ 74/w.re^3 := by
  rw [logNormalizedSinh_third_eq_exp_tail (by linarith only [hRe]) hIm]
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_div,norm_mul,norm_pow]
  rw [show ‖(8 : ℂ)‖ = 8 by norm_num,show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hRe₀ : 0 < w.re := by linarith only [hRe]
  have hden := norm_one_sub_sinhExpTail_lower hRe
  have hsum : ‖1+sinhExpTail w‖ ≤ 3/2 := by
    have h := norm_add_le (1 : ℂ) (sinhExpTail w)
    rw [norm_one] at h
    linarith only [h,norm_sinhExpTail_le_half hRe]
  have hterm₂ : 2/‖w‖^3 ≤ 2/w.re^3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hRe₀.le (Complex.re_le_norm w) 3)
  have hterm₁ : 8*‖sinhExpTail w‖*‖1+sinhExpTail w‖/‖1-sinhExpTail w‖^3 ≤ 72/w.re^3 := by
    have h := div_le_div_of_nonneg_left (show 0 ≤ 8*‖sinhExpTail w‖*‖1+sinhExpTail w‖ by positivity)
      (by norm_num : 0 < ((1 : ℝ)/2)^3) (pow_le_pow_left₀ (by norm_num) hden 3)
    refine h.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 8*‖sinhExpTail w‖)) (by norm_num)).trans ?_)
    have he := re_pow_mul_norm_sinhExpTail_le hRe₀.le 3
    norm_num at he
    apply (le_div_iff₀ (by positivity : 0 < w.re^3)).2
    norm_num
    nlinarith only [he]
  calc
    _ ≤ 72/w.re^3+2/w.re^3 := add_le_add hterm₁ hterm₂
    _ = _ := by ring

end Foulkes.FixedScale
