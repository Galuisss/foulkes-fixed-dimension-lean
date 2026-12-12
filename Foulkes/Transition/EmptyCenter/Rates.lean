import Foulkes.Transition.EmptyCenter.DiskEstimate

namespace Foulkes.FixedScale.Transition.EmptyCenter

open Real Spatial Spatial.Saddle
noncomputable section

variable {r : ℕ}

def rateConstant (r : ℕ) : ℝ :=
  16*spectralCost r 0*(r+3:ℝ)+singletonVarianceConstant r+shellVarianceConstant r+36

theorem rateConstant_pos (r : ℕ) : 0 < rateConstant r := by
  have := upper_pos r 0
  have := lowerConstant_pos r 0
  unfold rateConstant singletonVarianceConstant shellVarianceConstant
  positivity

theorem shellDecay_le_power (x : Sample r) (a : ℕ) (hd : x.d = a) (ha : 0 < (a:ℝ))
    {c : ℝ} (hv : -1/2 ≤ x.z.v 0)
    (horizon : 64*c*log a ≤ -x.z.v 0*(a:ℝ)) :
    exp (-(x.d:ℝ)*slack x.z.v 0/4) ≤ (a:ℝ)^(-(8*c)) := by
  let v := x.z.v 0
  have h : (1:ℝ)/2 ≤ exp v := by linarith only [hv,add_one_le_exp v]
  have hs : -v/2 ≤ slack x.z.v 0 := by
    calc
      _ ≤ exp v*(-v) := by linarith only [mul_le_mul_of_nonneg_right h (neg_nonneg.mpr (x.z.neg 0).le)]
      _ ≤ exp v*(exp (-v)-1) := mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (-v)]) (exp_pos v).le
      _ = _ := by rw [mul_sub,mul_one,← exp_add,add_neg_cancel,exp_zero]; rfl
  rw [show (x.d:ℝ) = (a:ℝ) by exact_mod_cast hd,rpow_def_of_pos ha]
  apply exp_le_exp.mpr
  linarith only [horizon,mul_le_mul_of_nonneg_left hs ha.le]

theorem axisRadius_le_power (x : Sample r) (a : ℕ) (ha : 0 < (a:ℝ)) {c D γ s₀ : ℝ}
    (hγ : 0 < γ) (hc : 16*c ≤ D*γ)
    (horizon : D*log a ≤ -x.z.v 0*(a:ℝ))
    (hlog : 0 ≤ log a) (hs₀ : s₀ ≤ (1-γ)*(a:ℝ)) :
    axisRadius x a s₀ ≤ (a:ℝ)^(-(8*c)) := by
  rw [axisRadius,rpow_def_of_pos ha]
  apply exp_le_exp.mpr
  have hm : γ*(a:ℝ) ≤ (a:ℝ)-s₀ := by linarith only [hs₀]
  have h₀ := mul_le_mul_of_nonneg_left hm (neg_nonneg.mpr (x.z.neg 0).le)
  have h₁ := mul_le_mul_of_nonneg_right horizon hγ.le
  have h₂ := mul_le_mul_of_nonneg_right hc hlog
  nlinarith only [h₀,h₁,h₂]

/-- Quantitative rate for the normalized quadratic error. The loss from the
three powers in the axis numerator is absorbed by the exponential horizon. -/
theorem centerCost_le_power (x : Sample r) (b : ℕ) {a c e R : ℝ}
    (ha : 1 ≤ a) (hc : 0 ≤ c) (hc' : c ≤ 1/3)
    (hε : e ≤ a^(-(8*c))) (haxis : R ≤ a^(-(8*c)))
    (hshell : exp (-(x.d:ℝ)*slack x.z.v 0/4) ≤ a^(-(8*c)))
    (hb : (b:ℝ)+2 ≤ a^(1+c)) (hvol : a^(1-c) ≤ volume x.z.v)
    (hw : a^(1-c) ≤ width x.z.v 0) (hm : a^(1-c) ≤ x.z.mass 0) :
    centerCost x b e R (axisOccupationBound b) ≤ rateConstant r*a^(-(2*c)) := by
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hp (y : ℝ) : 0 < a^y := rpow_pos_of_pos ha₀ _
  have h8 : a^(-(8*c)) ≤ a^(-(2*c)) := rpow_le_rpow_of_exponent_le ha (by linarith)
  have hsing : (volume x.z.v)⁻¹ ≤ a^(-(2*c)) := by
    calc
      _ ≤ (a^(1-c))⁻¹ := inv_anti₀ (hp _) hvol
      _ = a^(-(1-c)) := (rpow_neg ha₀.le _).symm
      _ ≤ _ := rpow_le_rpow_of_exponent_le ha (by linarith)
  have hB : axisOccupationBound b ≤ 3*a^(1+c) := by
    unfold axisOccupationBound
    linarith only [hb]
  have hN : 4*R*b*(axisOccupationBound b)^2 ≤ 36*a^(-(8*c))*(a^(1+c))^3 := by
    have hB' : 0 ≤ axisOccupationBound b := by unfold axisOccupationBound; positivity
    have hh := mul_le_mul (mul_le_mul_of_nonneg_left haxis (by norm_num : (0:ℝ) ≤ 4))
      (show (b:ℝ) ≤ a^(1+c) by linarith only [hb]) (Nat.cast_nonneg _) (by positivity)
    exact (mul_le_mul hh (pow_le_pow_left₀ hB' hB 2) (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hDen : (a^(1-c))^3 ≤ width x.z.v 0^2*x.z.mass 0 := by
    calc
      _ = (a^(1-c))^2*a^(1-c) := pow_succ _ _
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (hp _).le hw 2) hm (hp _).le (sq_nonneg _)
  have hN' : 4*R*b*(axisOccupationBound b)^2/(width x.z.v 0^2*x.z.mass 0) ≤ 36*a^(-(2*c)) := by
    refine (div_le_div₀ (by positivity) hN (pow_pos (hp _) _) hDen).trans_eq ?_
    rw [show 36*a^(-(8*c))*(a^(1+c))^3/(a^(1-c))^3 =
      36*(a^(-(8*c))*((a^(1+c))^3/(a^(1-c))^3)) by ring]
    congr 1
    simp only [← rpow_mul_natCast ha₀.le,← rpow_sub ha₀,← rpow_add ha₀, Nat.cast_ofNat]
    congr 1
    ring
  have hS := upper_pos r 0
  have hLow := lowerConstant_pos r 0
  have h₂ : singletonVarianceConstant r/volume x.z.v ≤ singletonVarianceConstant r*a^(-(2*c)) :=
    mul_le_mul_of_nonneg_left hsing (by unfold singletonVarianceConstant; positivity)
  have h₃ := mul_le_mul_of_nonneg_right (hshell.trans h8) (show 0 ≤ shellVarianceConstant r by
    unfold shellVarianceConstant; positivity)
  have h₁ := mul_le_mul_of_nonneg_right (hε.trans h8) (show 0 ≤ 16*spectralCost r 0*(r+3:ℝ) by positivity)
  have hSum := add_le_add (add_le_add (add_le_add h₁ h₂) h₃) hN'
  unfold centerCost rateConstant
  linarith only [hSum]

end
end Foulkes.FixedScale.Transition.EmptyCenter
