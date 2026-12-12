import Foulkes.Transition.ComplexAxis
import Foulkes.FixedScale.LargeBox.Weyl

namespace Foulkes.FixedScale.Transition

open Finset Real
open scoped BigOperators
noncomputable section

private theorem countMean_atom_diff {w w' : ℂ} (hw : ‖w‖ ≤ 1/2) (hw' : ‖w'‖ ≤ 1/2) :
    ‖w/(1-w)-w'/(1-w')‖ ≤ 4*‖w-w'‖ := by
  have hden (z : ℂ) (hz : ‖z‖ ≤ 1/2) : (1/2:ℝ) ≤ ‖1-z‖ := by
    have h := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at h
    linarith
  have h₁ : 1-w ≠ 0 := by
    intro h
    have hh := hden w hw
    rw [h,norm_zero] at hh
    norm_num at hh
  have h₂ : 1-w' ≠ 0 := by
    intro h
    have hh := hden w' hw'
    rw [h,norm_zero] at hh
    norm_num at hh
  rw [show w/(1-w)-w'/(1-w')=(w-w')/((1-w)*(1-w')) by field_simp [h₁,h₂]; ring,
    norm_div,norm_mul]
  have hD : (1/4:ℝ) ≤ ‖1-w‖*‖1-w'‖ :=
    (show (1/4:ℝ)=(1/2)*(1/2) by norm_num).trans_le
      (mul_le_mul (hden w hw) (hden w' hw') (by norm_num) (norm_nonneg _))
  have h := div_le_div_of_nonneg_left (norm_nonneg (w-w')) (by norm_num : (0:ℝ)<1/4) hD
  convert h using 1
  ring

private theorem countMean_atom_norm {w : ℂ} (hw : ‖w‖ ≤ 1/2) :
    ‖w/(1-w)‖ ≤ 2*‖w‖ := by
  rw [norm_div]
  have h := norm_sub_norm_le (1:ℂ) w
  rw [norm_one] at h
  exact (div_le_div_of_nonneg_left (norm_nonneg w) (by norm_num : (0:ℝ)<1/2)
    (by linarith)).trans_eq (by ring)

/-- A spatial phase changes the linear count coefficient by a first
moment of the zero-color numerator. -/
theorem axisNumeratorAt_deriv_phase_bound {v : ℝ} (hv : v < 0) (φ : ℝ)
    (d n : ℕ) {s : ℝ} (hs : s < (n:ℝ)+1)
    (hsmall : exp (v*((n:ℝ)+1-s)) ≤ 1/2) :
    ‖deriv (axisNumeratorAt ((v:ℂ)+Complex.I*φ) d n s) 0 -
      (axisCountDeriv v d n s:ℂ)‖ ≤
    |φ| * ∑ i ∈ range d,
      (2+8*|v| *((n:ℝ)+i+1-s))*exp (v*((n:ℝ)+i+1-s)) := by
  let p : ℂ := (v:ℂ)+Complex.I*φ
  have hpre : p.re = v := by simp [p,Complex.mul_re]
  have hp : p.re < 0 := hpre ▸ hv
  rw [← axisNumeratorAt_deriv_real hv d n hs,
    (axisNumeratorAt_hasDerivAt_zero hp d n hs).deriv,
    (axisNumeratorAt_hasDerivAt_zero (show (v:ℂ).re < 0 by simpa using hv) d n hs).deriv,
    ← sum_sub_distrib,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun i _ => ?_))
  let c : ℝ := (n:ℝ)+i+1-s
  have hc : 0 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α:=ℝ) i]
  let w := Complex.exp ((v:ℂ)*c)
  let w' := Complex.exp (p*c)
  have hw : ‖w‖=exp (v*c) := by simp [w,Complex.norm_exp,Complex.mul_re]
  have hw' : ‖w'‖=exp (v*c) := by simp [w',Complex.norm_exp,Complex.mul_re,hpre]
  have hsmall' : exp (v*c) ≤ 1/2 := by
    refine (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ hv.le)).trans hsmall
    dsimp [c]
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hdiff : ‖w'-w‖ ≤ 2*exp (v*c)*|φ| *c := by
    have hpW : w' = w * LargeBox.Saddle.chord (φ*c) := by
      dsimp only [w',w,p]
      rw [add_mul,Complex.exp_add,LargeBox.Saddle.chord,Complex.ofReal_mul,mul_assoc]
    rw [hpW,show w*LargeBox.Saddle.chord (φ*c)-w=w*(LargeBox.Saddle.chord (φ*c)-1) by ring,
      norm_mul,hw]
    have h := LargeBox.Saddle.chord_bound (φ*c)
    rw [abs_mul,abs_of_nonneg hc] at h
    exact (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq (by ring)
  have hphase : ‖p-(v:ℂ)‖=|φ| := by simp [p,Complex.norm_real,Real.norm_eq_abs]
  have harg : (n:ℂ)+i+1-s=(c:ℂ) := by unfold c; push_cast; rfl
  rw [harg]
  change ‖p*w'/(1-w')-(v:ℂ)*w/(1-w)‖ ≤ |φ| *((2+8*|v| *c)*exp (v*c))
  have he : p*w'/(1-w')-(v:ℂ)*w/(1-w) =
      (p-v)*(w'/(1-w'))+v*(w'/(1-w')-w/(1-w)) := by
    simp only [div_eq_mul_inv]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,hphase,Complex.norm_real,Real.norm_eq_abs]
  have ha := countMean_atom_norm (hw'.trans_le hsmall')
  rw [hw'] at ha
  have hb := (countMean_atom_diff (hw'.trans_le hsmall') (hw.trans_le hsmall')).trans
    (mul_le_mul_of_nonneg_left hdiff (by norm_num))
  refine (add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hb (abs_nonneg _))).trans_eq ?_
  ring

end
end Foulkes.FixedScale.Transition
