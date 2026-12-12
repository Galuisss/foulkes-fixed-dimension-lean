import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

namespace Foulkes.FixedScale.LargeBox.AtomLog
open Complex Set
noncomputable section

variable {p : ℂ} (θ : ℝ)
def arg (p : ℂ) (θ t : ℝ) := p * exp (I*θ*t)
def value (p : ℂ) (θ t : ℝ) := -log (1-arg p θ t)
def density (p : ℂ) (θ t : ℝ) := arg p θ t / (1-arg p θ t)
def curve (p : ℂ) (θ t : ℝ) := arg p θ t / (1-arg p θ t)^2
def jerk (p : ℂ) (θ t : ℝ) := arg p θ t * (1+arg p θ t) / (1-arg p θ t)^3

theorem norm_arg (p : ℂ) (t : ℝ) : ‖arg p θ t‖ = ‖p‖ := by
  simp [arg,norm_exp]

theorem slit (hp : ‖p‖ < 1) (t : ℝ) : 1-arg p θ t ∈ slitPlane := by
  apply Or.inl
  simp only [sub_re,one_re,sub_pos]
  exact (re_le_norm _).trans_lt ((norm_arg θ p t).trans_lt hp)

theorem denom (hp : ‖p‖ < 1) (t : ℝ) : 1-arg p θ t ≠ 0 := slitPlane_ne_zero (slit θ hp t)

theorem deriv_arg (p : ℂ) (t : ℝ) :
    HasDerivAt (arg p θ) (I*θ*arg p θ t) t := by
  have h := ((ofRealCLM.hasDerivAt (x:=t)).const_mul (I*θ)).cexp.const_mul p
  convert h using 1
  · rfl
  simp only [arg,ofRealCLM_apply,ofReal_one]; ring

theorem deriv_value (hp : ‖p‖ < 1) (t : ℝ) :
    HasDerivAt (value p θ) (I*θ*density p θ t) t := by
  have h := (((deriv_arg θ p t).const_sub 1).clog_real (slit θ hp t)).neg
  convert h using 1
  · rfl
  unfold density; ring

theorem deriv_density (hp : ‖p‖ < 1) (t : ℝ) :
    HasDerivAt (density p θ) (I*θ*curve p θ t) t := by
  have h := deriv_arg θ p t
  convert h.div (h.const_sub 1) (denom θ hp t) using 1
  · rfl
  unfold curve; ring

theorem deriv_curve (hp : ‖p‖ < 1) (t : ℝ) :
    HasDerivAt (curve p θ) (I*θ*jerk p θ t) t := by
  have h := deriv_arg θ p t
  convert h.div ((h.const_sub 1).pow 2) (pow_ne_zero _ (denom θ hp t)) using 1
  · rfl
  unfold jerk
  simp only [Pi.pow_apply]
  field_simp [denom θ hp t]
  ring

theorem jerk_bound (hp : ‖p‖ < 1) (t : ℝ) :
    ‖jerk p θ t‖ ≤ 2*‖p‖/(1-‖p‖)^3 := by
  have hd := norm_sub_norm_le (1:ℂ) (arg p θ t)
  rw [norm_one,norm_arg] at hd
  have hs := norm_add_le (1:ℂ) (arg p θ t)
  rw [norm_one,norm_arg] at hs
  rw [jerk,norm_div,norm_mul,norm_arg,norm_pow]
  refine div_le_div₀ (by positivity) ?_ (pow_pos (sub_pos.mpr hp) _)
    (pow_le_pow_left₀ (sub_nonneg.mpr hp.le) hd _)
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)

end
end Foulkes.FixedScale.LargeBox.AtomLog
