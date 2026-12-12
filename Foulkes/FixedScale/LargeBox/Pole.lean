import Foulkes.FixedScale.Color.Radius

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Foulkes.Finite Real Color
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d)

theorem line_count :
    ∑ j ∈ range x.a, binaryDensity (z.u-tilt z.v*j) ≤ (n:ℝ) := by
  let g (f : Fin (r+1) → ℕ) (j : ℕ) :=
    binaryDensity (parameter z.u z.v f-tilt z.v*j)
  have hp (f : Fin (r+1) → ℕ) (j : ℕ) : 0 ≤ g f j := by
    have h : parameter z.u z.v f ≤ z.u :=
      add_le_of_nonpos_right (sum_nonpos fun i _ =>
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (z.v_nonpos _))
    exact density_nonneg ((sub_le_self _ (mul_nonneg (tilt_nonneg z) (Nat.cast_nonneg j))).trans_lt
      (h.trans_lt z.data.1))
  have hsum := eulerSaddleEquations_count z.d_pos z.eqs z.size
  rw [color_sum (le_refl d) z.v z.eqs.1 z.u binaryDensity] at hsum
  have hs : ∑ j ∈ range (d+1-Color.size (0:Fin (r+1) → ℕ)), g 0 j ≤ n :=
    (single_le_sum (f:=fun f : Fin (r+1) → ℕ => ∑ j ∈ range (d+1-Color.size f), g f j)
      (fun f _ => sum_nonneg fun j _ => hp f j) (zero_mem (b:=d))).trans_eq hsum
  have hf : ∑ j ∈ range x.a, g 0 j ≤ n := (sum_le_sum_of_subset_of_nonneg
    (range_mono (by rw [size_zero,Nat.sub_zero]; exact z.hd.trans (Nat.le_succ _)))
    (fun j _ _ => hp 0 j)).trans hs
  simpa [g] using hf

theorem log_step {u θ Θ a : ℝ} (hu : u < 0) (hθ : 0 ≤ θ)
    (ha : 0 < a) (hΘ : 1 ≤ Θ) (ht : θ*a ≤ Θ) (j : ℕ) :
    log (-u+Θ/a*(j+1:ℕ)) - log (-u+Θ/a*j) ≤
      Θ/a*(1+binaryDensity (u-θ*j)) := by
  have hc := zero_lt_one.trans_le hΘ
  have hl : 0 < -u+Θ/a*j := add_pos_of_pos_of_nonneg (neg_pos.mpr hu) (by positivity)
  have he := mul_le_mul_of_nonneg_right ((le_div_iff₀ ha).mpr ht) (Nat.cast_nonneg j)
  have harg := (sub_le_self u (mul_nonneg hθ (Nat.cast_nonneg j))).trans_lt hu
  have hd : 0 < 1-exp (u-θ*j) := sub_pos.mpr (exp_lt_one_iff.mpr harg)
  have hden : 1-exp (u-θ*j) ≤ -u+Θ/a*j := by linarith only [he,add_one_le_exp (u-θ*j)]
  have hm : 1/(-u+Θ/a*j) ≤ 1+binaryDensity (u-θ*j) := by
    refine (one_div_le_one_div_of_le hd hden).trans_eq ?_
    unfold binaryDensity
    field_simp; ring
  have hs := log_le_sub_one_of_pos (show 0 < (-u+Θ/a*j+Θ/a)/(-u+Θ/a*j) by positivity)
  rw [log_div (by positivity) hl.ne',add_div,div_self hl.ne'] at hs
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,← add_assoc]
  refine hs.trans ?_
  rw [add_sub_cancel_left,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

/-- The first two letters alone force a uniform distance from the pole.
The logarithmic lower bound is obtained by telescoping along the first edge. -/
theorem pole_bound {C Θ : ℝ} (hn : (n:ℝ) ≤ C*x.a) (hΘ : 1 ≤ Θ)
    (ht : tilt z.v*x.a ≤ Θ) : exp (-(Θ*(1+C))) ≤ -z.u := by
  have ha := x.a_pos
  have hs := sum_le_sum (s:=range x.a) fun j _ => log_step z.data.1 (tilt_nonneg z) ha hΘ ht j
  rw [sum_range_sub (fun j : ℕ => log (-z.u+Θ/x.a*j)),Nat.cast_zero,mul_zero,add_zero,
    div_mul_cancel₀ _ ha.ne',← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at hs
  have hp : 1 ≤ -z.u+Θ := by linarith only [hΘ,z.data.1]
  have h₁ : (x.a:ℝ)+(∑ j ∈ range x.a, binaryDensity (z.u-tilt z.v*j)) ≤
      (1+C)*x.a := by linarith only [z.line_count,hn]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (div_nonneg (zero_le_one.trans hΘ) ha.le)
  rw [mul_comm _ (x.a:ℝ),← mul_assoc,div_mul_cancel₀ _ ha.ne'] at h₂
  rw [← le_log_iff_exp_le (neg_pos.mpr z.data.1)]
  linarith only [log_nonneg hp,hs,h₂]

end
end Foulkes.FixedScale.LargeBox.Saddle
