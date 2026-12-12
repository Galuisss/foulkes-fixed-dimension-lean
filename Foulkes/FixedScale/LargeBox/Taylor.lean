import Foulkes.FixedScale.LargeBox.AtomLog

namespace Foulkes.FixedScale.LargeBox.AtomLog
open Complex Set
noncomputable section
variable {p : ℂ} (θ : ℝ)

theorem zero_bound {f g : ℝ → ℂ} {C : ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    (h₀ : f 0 = 0) (hC : ∀ t ∈ Icc (0:ℝ) 1, ‖g t‖ ≤ C) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖f t‖ ≤ C := by
  have h' := norm_image_sub_le_of_norm_deriv_le_segment' (a:=(0:ℝ)) (b:=1)
    (fun y _ => (h y).hasDerivWithinAt) (fun y hy => hC y (Ico_subset_Icc_self hy)) t ht
  rw [h₀,sub_zero,sub_zero] at h'
  exact h'.trans (mul_le_of_le_one_right ((norm_nonneg _).trans (hC t ht)) ht.2)

def linear (p : ℂ) (θ t : ℝ) := value p θ t - value p θ 0 - I*θ*density p θ 0*t
def remainder (p : ℂ) (θ t : ℝ) := linear p θ t - (I*θ)^2*curve p θ 0*(t:ℂ)^2/2
def firstError (p : ℂ) (θ t : ℝ) := density p θ t - density p θ 0 - I*θ*curve p θ 0*t

theorem ofReal_deriv (t : ℝ) : HasDerivAt (fun x : ℝ => (x:ℂ)) 1 t := by
  simpa only [ofRealCLM_apply,ofReal_one] using! ofRealCLM.hasDerivAt (x:=t)

theorem deriv_firstError (hp : ‖p‖ < 1) (t : ℝ) :
    HasDerivAt (firstError p θ) (I*θ*(curve p θ t-curve p θ 0)) t := by
  convert ((deriv_density θ hp t).sub_const (density p θ 0)).sub
    ((ofReal_deriv t).const_mul (I*θ*curve p θ 0)) using 1
  · rfl
  · ring

theorem deriv_linear (hp : ‖p‖ < 1) (t : ℝ) :
    HasDerivAt (linear p θ) (I*θ*(density p θ t-density p θ 0)) t := by
  convert ((deriv_value θ hp t).sub_const (value p θ 0)).sub
    ((ofReal_deriv t).const_mul (I*θ*density p θ 0)) using 1
  · rfl
  · ring

theorem deriv_remainder (hp : ‖p‖ < 1) (t : ℝ) :
    HasDerivAt (remainder p θ) (I*θ*firstError p θ t) t := by
  convert (deriv_linear θ hp t).sub
    ((((ofReal_deriv t).pow 2).const_mul ((I*θ)^2*curve p θ 0)).div_const 2) using 1
  · rfl
  · unfold firstError; ring

theorem first_bound (hp : ‖p‖ < 1) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖firstError p θ s‖ ≤ 2*‖p‖/(1-‖p‖)^3 * |θ|^2 := by
  let K := 2*‖p‖/(1-‖p‖)^3
  have h₁ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖curve p θ t-curve p θ 0‖ ≤ K*|θ| := by
    refine zero_bound (f:=fun t => curve p θ t-curve p θ 0)
      (fun y => (deriv_curve θ hp y).sub_const _) (sub_self _) ?_ t ht
    intro y _
    rw [norm_mul,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (jerk_bound θ hp y) (abs_nonneg _)
  have h₂ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖firstError p θ t‖ ≤ K*|θ|^2 := by
    refine zero_bound (deriv_firstError θ hp) (by simp [firstError]) ?_ t ht
    intro y hy
    rw [norm_mul,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,mul_comm,pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h₁ _ hy) (abs_nonneg _)
  exact h₂ s hs

/-- A cubic bound with the small factor ‖p‖ intact, uniform in all real
phases and valid under complex perturbations of the radius. -/
theorem taylor (hp : ‖p‖ < 1) :
    ‖remainder p θ 1‖ ≤ 2*‖p‖/(1-‖p‖)^3 * |θ|^3 := by
  refine zero_bound (deriv_remainder θ hp) (by simp [remainder,linear]) ?_ 1 (right_mem_Icc.mpr zero_le_one)
  intro y hy
  rw [norm_mul,norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,mul_comm,pow_succ |θ| 2,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (first_bound θ hp _ hy) (abs_nonneg _)

end
end Foulkes.FixedScale.LargeBox.AtomLog
