import Foulkes.FixedScale.LargeBox.Taylor

namespace Foulkes.FixedScale.LargeBox.AtomLog
open Complex Set
noncomputable section

variable {p H : ℂ} (θ : ℝ)

theorem deriv_linear_radius {f : ℝ → ℂ} {t : ℝ} (h : HasDerivAt f (H*f t) t)
    (hp : ‖f t‖ < 1) :
    HasDerivAt (fun s => linear (f s) θ 1) (H * firstError (f t) θ 1) t := by
  have ha (u : ℝ) : HasDerivAt (fun s => arg (f s) θ u) (H*arg (f t) θ u) t := by
    simpa only [arg,mul_assoc] using h.mul_const (exp (I*θ*u))
  have hv (u : ℝ) : HasDerivAt (fun s => value (f s) θ u) (H*density (f t) θ u) t := by
    convert (((ha u).const_sub 1).clog_real (slit θ hp u)).neg using 1
    · rfl
    unfold density; ring
  have hd : HasDerivAt (fun s => density (f s) θ 0) (H*curve (f t) θ 0) t := by
    convert (ha 0).div ((ha 0).const_sub 1) (denom θ hp 0) using 1
    · rfl
    unfold curve; ring
  convert ((hv 1).sub (hv 0)).sub ((hd.const_mul (I*θ)).mul_const (↑(1:ℝ))) using 1
  · rfl
  unfold firstError; ring

theorem shift_bound {a q B : ℝ} (hq : q < 1)
    (hs : Real.exp (a+‖H‖) ≤ q) (hB : ‖H‖ * Real.exp (a+‖H‖) ≤ B) :
    ‖linear (exp (a+H)) θ 1 - linear (Real.exp a) θ 1‖ ≤
      2*B/(1-q)^3 * θ^2 := by
  let f (s : ℝ) := exp (a + s*H)
  have hu (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : ‖f s‖ ≤ Real.exp (a+‖H‖) := by
    rw [show f s = _ from rfl,norm_exp,Real.exp_le_exp,add_re,ofReal_re]
    refine add_le_add le_rfl ((re_le_norm _).trans ?_)
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg h.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2
  have hd (s : ℝ) : HasDerivAt f (H * f s) s := by
    convert (((ofReal_deriv s).mul_const H).const_add (a:ℂ)).cexp using 1
    unfold f; ring
  let g (s : ℝ) := linear (f s) θ 1
  have ht (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) :=
    deriv_linear_radius θ (hd s) (((hu s h).trans hs).trans_lt hq)
  have hb (s : ℝ) (h : s ∈ Ico (0:ℝ) 1) :
      ‖H * firstError (f s) θ 1‖ ≤ 2*B/(1-q)^3 * θ^2 := by
    have hu' := hu s (Ico_subset_Icc_self h)
    have hq' := hu'.trans hs
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left
      (first_bound θ (hq'.trans_lt hq) 1 (by simp)) (norm_nonneg H)).trans ?_
    rw [← mul_assoc,sq_abs,← mul_div_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hB0 : 0 ≤ B := le_trans (by positivity) hB
    apply div_le_div₀ (by positivity) _ (pow_pos (sub_pos.mpr hq) _)
      (pow_le_pow_left₀ (sub_pos.mpr hq).le (sub_le_sub_left hq' _) _)
    linarith only [mul_le_mul_of_nonneg_left hu' (norm_nonneg H),hB]
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (f:=g) (a:=(0:ℝ)) (b:=1)
    (fun y hy => (ht y hy).hasDerivWithinAt) hb 1 (by simp)
  simpa [g,f,Complex.ofReal_exp] using he

end
end Foulkes.FixedScale.LargeBox.AtomLog
