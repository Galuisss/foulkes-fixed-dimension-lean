import Foulkes.Transition.EmptyCenter.Split

namespace Foulkes.FixedScale.Transition.EmptyCenter

open Finset Real Spatial
open LargeBox (Phases)
open scoped Classical
noncomputable section

variable {r : ℕ}

/-- The numerator poles remain uniformly small on the entire angular segment
when the complex count center stays inside a fixed fraction of the unused count. -/
theorem numerator_segment_le {v s₀ φ : ℝ} {p s : ℂ} (hv : v < 0)
    (hp : ‖p-(v:ℂ)‖ ≤ -v/8) (hφ : |φ| ≤ -v) (n i : ℕ)
    (hs₀ : s₀ ≤ n) (hs : ‖s-(s₀:ℂ)‖ ≤ ((n:ℝ)-s₀)/8)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖Complex.exp (p*((n:ℂ)+i+1-s) + (Complex.I*(φ:ℂ)*((n:ℂ)+i+1-s))*(t:ℂ))‖ ≤
      exp (v*((n:ℝ)-s₀)/2) := by
  let m := (n:ℝ)+i+1-s₀
  let Δ := (s₀:ℂ)-s
  let y := p+Complex.I*(φ:ℂ)*(t:ℂ)
  have hm : 0 ≤ m := by unfold m; linarith only [hs₀,Nat.cast_nonneg (α:=ℝ) i]
  have hm' : (n:ℝ)-s₀ ≤ m := by unfold m; linarith only [Nat.cast_nonneg (α:=ℝ) i]
  have hΔ : ‖Δ‖ ≤ m/8 := (by simpa only [Δ,norm_sub_rev] using hs :
    ‖Δ‖ ≤ ((n:ℝ)-s₀)/8).trans (div_le_div_of_nonneg_right hm' (by norm_num))
  have hy : ‖y‖ ≤ (17:ℝ)/8*(-v) := by
    have hp' := norm_sub_le_norm_sub_add_norm_sub p (v:ℂ) 0
    simp only [sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_neg hv] at hp'
    have ht0 := mul_le_mul hφ ht.2 ht.1 (neg_nonneg.mpr hv.le)
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,one_mul,abs_of_nonneg ht.1]
    linarith only [hp,hp',ht0]
  have hre : y.re ≤ v-v/8 := by
    have h := (Complex.re_le_norm (p-(v:ℂ))).trans hp
    simp only [Complex.sub_re,Complex.ofReal_re] at h
    simp only [y,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
    linarith only [h]
  have hocc : ((n:ℂ)+i+1-s) = (m:ℂ)+Δ := by
    unfold m Δ
    push_cast
    ring
  have he : p*((n:ℂ)+i+1-s) + (Complex.I*(φ:ℂ)*((n:ℂ)+i+1-s))*(t:ℂ) =
      y*((m:ℂ)+Δ) := by rw [hocc]; unfold y; ring
  rw [he,Complex.norm_exp]
  apply exp_le_exp.mpr
  rw [mul_add,Complex.add_re,Complex.mul_re y (m:ℂ),Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have h₁ := mul_le_mul_of_nonneg_right hre hm
  have h₂ : (y*Δ).re ≤ (17/8*(-v))*(m/8) := (Complex.re_le_norm (y*Δ)).trans (by
    rw [norm_mul]
    exact mul_le_mul hy hΔ (norm_nonneg _) (mul_nonneg (by norm_num) (neg_nonneg.mpr hv.le)))
  have h₃ := mul_le_mul_of_nonpos_left hm' hv.le
  nlinarith only [h₁,h₂,h₃,mul_nonneg (neg_nonneg.mpr hv.le) hm]

theorem numeratorCenter_bound (x : Sample r) (d n : ℕ) (s : ℂ) (p : Fin (r+2) → ℂ)
    (V : Phases r) {R B : ℝ} (hR : 0 ≤ R) (hR' : R ≤ 1/2)
    (hoccup : ∀ i ∈ range d, ‖(n:ℂ)+i+1-s‖ ≤ B)
    (hPole : ∀ i ∈ range d, ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖Complex.exp (p 0*((n:ℂ)+i+1-s) + (phase (x.phi false V) 0*((n:ℂ)+i+1-s))*(t:ℂ))‖ ≤ R) :
    ‖numeratorCenter d n s p (x.phi false V)‖ ≤
      (4*R*d*B^2/(width x.z.v 0 ^ 2*x.z.mass 0))*‖V‖^2 := by
  let φ := x.phi false V
  have hR₀ : R < 1 := hR'.trans_lt (by norm_num)
  have hCurv : R/(1-R)^2 ≤ 4*R := by
    rw [div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr hR₀)),mul_comm (4:ℝ),mul_assoc]
    exact le_mul_of_one_le_right hR (by nlinarith only [hR',sq_nonneg (1/2-R)])
  have hφ : φ 0 ^ 2 ≤ ‖V‖^2/(width x.z.v 0 ^ 2*x.z.mass 0) := by
    have he := x.z.angle_eval false V 0
    change width x.z.v 0*φ 0 = _ at he
    have hs := congrArg (fun x : ℝ => x^2) he
    simp only [mul_pow,div_pow,sq_sqrt (x.z.mass_pos 0).le] at hs
    have hW := x.z.width_pos 0
    have hM := x.z.mass_pos 0
    rw [le_div_iff₀ (by positivity),show φ 0^2*(width x.z.v 0^2*x.z.mass 0) =
      (width x.z.v 0^2*φ 0^2)*x.z.mass 0 by ring,hs,div_mul_cancel₀ _ hM.ne']
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm V _) _
  have hb (i : ℕ) (hi : i ∈ range d) :
      ‖centered (p 0*((n:ℂ)+i+1-s)) (phase φ 0*((n:ℂ)+i+1-s))‖ ≤
        4*R*(B^2*(‖V‖^2/(width x.z.v 0 ^ 2*x.z.mass 0))) := by
    have h := norm_centered_le hR₀ (hPole i hi)
    rw [norm_mul, phase, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow,sq_abs,mul_comm (φ 0 ^ 2)] at h
    refine h.trans (mul_le_mul hCurv (mul_le_mul ?_ hφ (sq_nonneg _) (sq_nonneg _)) (by positivity) (by positivity))
    exact pow_le_pow_left₀ (norm_nonneg _) (hoccup i hi) _
  unfold numeratorCenter
  refine ((norm_sum_le _ _).trans (sum_le_sum hb)).trans_eq ?_
  simp only [sum_const,card_range,nsmul_eq_mul,div_eq_mul_inv]
  ring

end
end Foulkes.FixedScale.Transition.EmptyCenter
