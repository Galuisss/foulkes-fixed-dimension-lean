import Foulkes.FixedScale.BinaryComplexStrip

open Set

namespace Foulkes.FixedScale

private theorem realNormalizedSinh_le_exp {x : ℝ} (hx : 0 ≤ x) :
    realNormalizedSinh x ≤ Real.exp x := by
  by_cases h : x = 0
  · simp [h,realNormalizedSinh]
  have hx' : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
  rw [realNormalizedSinh,ite_eq_right h,div_le_iff₀ hx']
  have hE := Real.add_one_le_exp (-2*x)
  have he : Real.exp (-2*x)*Real.exp x = Real.exp (-x) := by
    rw [← Real.exp_add,show -2*x+x=-x by ring]
  have hMul := mul_le_mul_of_nonneg_right hE (Real.exp_pos x).le
  rw [he] at hMul
  rw [Real.sinh_eq]
  linarith only [hMul]

/-- An explicit real-axis lower bound on the reference log-ratio
slope including the zero-tilt endpoint. -/
theorem binaryReferenceSlope_lower {β a b : ℝ} (hβ : 0 ≤ β) (ha : 0 < a) (hab : a ≤ b) :
    (b-a)/(b^2*Real.exp (β*b)) ≤ binaryReferenceSlope β a b := by
  have hb : 0 < b := ha.trans_le hab
  have hterm (x : ℝ) (hx : x ∈ Icc a b) :
      1/(b^2*Real.exp (β*b)) ≤ binaryRealKernel β x := by
    have hx₀ : 0 < x := ha.trans_le hx.1
    have hsinh : realNormalizedSinh (x*β/2)^2 ≤ Real.exp (β*b) := by
      have h₁ := pow_le_pow_left₀ (realNormalizedSinh_pos (show 0 ≤ x*β/2 by positivity)).le
        (realNormalizedSinh_le_exp (show 0 ≤ x*β/2 by positivity)) 2
      have h₂ : Real.exp (x*β/2)^2 ≤ Real.exp (β*b) := by
        rw [pow_two,← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_right hx.2 hβ]
      exact h₁.trans h₂
    unfold binaryRealKernel
    apply one_div_le_one_div_of_le
    · exact mul_pos (by positivity) (pow_pos (realNormalizedSinh_pos (by positivity)) _)
    · exact mul_le_mul (pow_le_pow_left₀ hx₀.le hx.2 2) hsinh (by positivity) (by positivity)
  have hcont := continuousOn_binaryRealKernel (a := a) (b := b) hβ ha
  have hCu : ContinuousOn (binaryRealKernel β) (uIcc a b) := by rwa [uIcc_of_le hab]
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab (intervalIntegrable_const (c := 1/(b^2*Real.exp (β*b))))
    hCu.intervalIntegrable hterm
  simpa only [intervalIntegral.integral_const,smul_eq_mul,mul_one_div,binaryReferenceSlope] using h

/-- A unit integer gap and a logarithmic tilted scale give an inverse
power bound on the slope. -/
theorem binaryReferenceSlope_lower_rpow {β a b B : ℝ} (hβ : 0 ≤ β) (ha : 0 < a)
    (hab : a+1 ≤ b) (hscale : β*b ≤ B*Real.log b) :
    b ^ (-(B+2)) ≤ binaryReferenceSlope β a b := by
  have hb : 0 < b := by linarith only [ha,hab]
  have hba : a ≤ b := by linarith only [hab]
  have hbGap : 1 ≤ b-a := by linarith only [hab]
  refine le_trans ?_ (binaryReferenceSlope_lower hβ ha hba)
  have he : Real.exp (β*b) ≤ b^B := by
    rw [Real.rpow_def_of_pos hb,mul_comm (Real.log b)]
    exact Real.exp_le_exp.mpr hscale
  calc
    _ = 1/(b^2*b^B) := by
      rw [Real.rpow_neg hb.le,← Real.rpow_natCast,← Real.rpow_add hb]
      norm_num
      ring_nf
    _ ≤ 1/(b^2*Real.exp (β*b)) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left he (by positivity))
    _ ≤ _ := div_le_div_of_nonneg_right hbGap (by positivity)

end Foulkes.FixedScale
