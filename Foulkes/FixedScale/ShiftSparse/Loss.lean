import Foulkes.FixedScale.ShiftSparse.Step
import Foulkes.FixedScale.Spatial.Variance

namespace Foulkes.FixedScale.ShiftSparse

open Finset Real Parts Spatial

noncomputable section

theorem layerCost_le {r d : ℕ} (x : Configuration r) {w : Fin (r+2) → ℝ} (ξ n C : ℝ)
    (z : Saddle d w (-ξ)) (hξ : 0 ≤ ξ) (hn : |z.countMean-n| ≤ √z.variance) :
    layerCost (d:=d) x z.v ξ n C ≤
      8*ξ*(∑ i, width z.v i) + 2*(2:ℝ)^(r+2)*tiltMixedConstant*ξ^(3/2:ℝ)*volume z.v +
        1 + C*log x.a := by
  let S := parts (r+2) d 2
  let T := 4*ξ*(∑ i, width z.v i) + (2:ℝ)^(r+2)*tiltMixedConstant*ξ^(3/2:ℝ)*volume z.v
  have hT₀ : 0 ≤ T := by
    have h₁ := sum_nonneg fun i (_ : i ∈ univ) ↦ zero_le_one.trans (width_ge z.neg i)
    have h₂ := z.volume_pos.le
    have h₃ := tiltMixedConstant_nonneg
    unfold T
    positivity
  have hT : ξ^2*z.variance ≤ 2*T := (countTilt_variance_le (nonsingleton _ _) z.neg hξ).trans
    (mul_le_mul_of_nonneg_left (countTiltLoss_le (nonsingleton _ _) z.neg hξ) (by norm_num))
  have hN : (ξ*|z.countMean-n|)^2 ≤ ξ^2*z.variance := by
    calc
      _ ≤ (ξ*√z.variance)^2 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hn hξ) _
      _ = _ := by rw [mul_pow,sq_sqrt z.variance_pos.le]
  have he : ξ*|z.countMean-n| ≤ 1+T := by
    rw [← sq_le_sq₀ (by positivity) (by linarith only [hT₀])]
    exact (hN.trans hT).trans (by nlinarith only [sq_nonneg T])
  unfold layerCost
  change T+ξ*|z.countMean-n|+C*log x.a ≤ _
  unfold T at he ⊢
  linarith only [he]

theorem tailSize_le_of_legal {r : ℕ} (x : Configuration r) (hx : x.Legal) :
    (x.tailSize:ℝ)+1 ≤ 2*(x.a:ℝ)^2 := by
  have hB : (x.tailSize:ℝ) ≤ (x.a:ℝ)^2 := by
    exact_mod_cast (show x.tailSize ≤ x.a^2 from (Nat.le_add_right _ _).trans hx)
  have ha : 1 ≤ (x.a:ℝ) := by exact_mod_cast (show 1 ≤ x.a by have := x.a_ge_two; omega)
  linarith only [hB,one_le_pow₀ (n:=2) ha]

theorem shellLoss_le {r : ℕ} (x : Configuration r) (j : ℕ) (hx : x.Legal)
    (v : Fin (r+2) → ℝ) (hl : 1 ≤ log x.a)
    (hCut : 2*((x.tailSize:ℝ)+1)^(r+2)*exp ((x.a:ℝ)*v 0) ≤ 1) :
    shellLoss x j v ≤ (log (2^(r+3)*(r+2).factorial) + 2*(r+3:ℝ)+1)*log x.a := by
  let A := (horizontalPredecessors (fun i ↦ x.rows i.succ) (j+1)).card
  let B := (2:ℝ)^(r+3)*(r+2).factorial
  have hB : 1 ≤ B := by
    unfold B
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by exact_mod_cast Nat.factorial_pos _)
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have h₁ := tailSize_le_of_legal x hx
  have h₂ : (x.second:ℝ)+1 ≤ 2*(x.a:ℝ)^2 := by
    have hB : (x.second:ℝ) ≤ (x.tailSize:ℝ) := by
      apply Nat.cast_le.mpr
      rw [Configuration.tailSize,Fin.sum_univ_succ]
      exact Nat.le_add_right _ _
    linarith only [hB,h₁]
  have hμ (a b : Fin (r+2)) (hab : a ≤ b) := x.sorted (Fin.succ_le_succ_iff.mpr hab)
  have hc : (A:ℝ) ≤ ((x.second:ℝ)+1)^(r+2) := by exact_mod_cast card_horizontalPredecessors_le hμ (j+1)
  have he : (A:ℝ)*((x.tailSize:ℝ)+1)*(r+2).factorial ≤ B*(x.a:ℝ)^(2*(r+3)) := by
    have h₃ := hc.trans (pow_le_pow_left₀ (by positivity) h₂ _)
    have h₄ := mul_le_mul h₃ h₁ (by positivity) (by positivity)
    refine (mul_le_mul_of_nonneg_right h₄ (by positivity : (0:ℝ) ≤ (r+2).factorial)).trans_eq ?_
    unfold B
    rw [mul_pow,← pow_mul,show 2*(r+3) = 2*(r+2)+2 by omega,pow_add (x.a:ℝ),pow_succ (2:ℝ) (r+2)]
    ring
  have hp : log ((A:ℝ)*((x.tailSize:ℝ)+1)*(r+2).factorial) ≤
      log B + (2*(r+3:ℝ))*log x.a := by
    have hcast : 2*(r+3:ℝ) = ((2*(r+3):ℕ):ℝ) := by push_cast; ring
    rw [hcast,← log_pow (x.a:ℝ),← log_mul hB₀.ne' (pow_pos x.a_pos _).ne']
    by_cases hA : A = 0
    · simp only [hA,Nat.cast_zero,zero_mul,log_zero]
      exact log_nonneg (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by
        exact_mod_cast (show 1 ≤ x.a from (by have := x.a_ge_two; omega)))))
    · exact log_le_log (by positivity : 0 < (A:ℝ)*((x.tailSize:ℝ)+1)*(r+2).factorial) he
  unfold shellLoss
  change log ((A:ℝ)*((x.tailSize:ℝ)+1)*(r+2).factorial)+_ ≤ (log B+_+1)*log x.a
  nlinarith only [hp,hCut,hl,mul_le_mul_of_nonneg_left hl (log_nonneg hB)]

/-- A width smaller than `a/log a` suppresses all oversized parts. -/
theorem shell_cutoff_small {r : ℕ} (x : Configuration r) (hx : x.Legal)
    {v : Fin (r+2) → ℝ} (hv : ∀ i, v i < 0) (hl : 1 ≤ log x.a)
    (hWidth : (log ((2:ℝ)^(r+3)) + 2*(r+2:ℝ)+1) * width v 0 * log x.a ≤ x.a) :
    exp ((x.a:ℝ)*v 0) ≤ 1/2 ∧
      2*((x.tailSize:ℝ)+1)^(r+2)*exp ((x.a:ℝ)*v 0) ≤ 1 := by
  let B := (2:ℝ)^(r+3)
  let c := log B + 2*(r+2:ℝ)+1
  have hB : 1 ≤ B := one_le_pow₀ (by norm_num)
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have h₁ := (pow_le_pow_left₀ (by positivity) (tailSize_le_of_legal x hx) (r+2))
  have h₂ : 2*((x.tailSize:ℝ)+1)^(r+2) ≤ B*(x.a:ℝ)^(2*(r+2)) := by
    refine (mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans_eq ?_
    unfold B
    rw [mul_pow,← pow_mul,pow_succ (2:ℝ) (r+2)]
    ring
  have hA : c*log x.a ≤ (x.a:ℝ)*(-v 0) := by
    have hp := zero_lt_one.trans_le (width_ge hv 0)
    have hh : c*log x.a*width v 0 ≤ (x.a:ℝ)*(-v 0)*width v 0 := by
      refine (show c*log x.a*width v 0 ≤ (x.a:ℝ) by linarith only [hWidth]).trans ?_
      rw [mul_assoc]
      exact le_mul_of_one_le_right x.a_pos.le (width_lower hv 0)
    exact le_of_mul_le_mul_right hh hp
  have hL : log B + 2*(r+2:ℝ)*log x.a ≤ (x.a:ℝ)*(-v 0) := by
    nlinarith only [hA,hl,mul_le_mul_of_nonneg_left hl (log_nonneg hB)]
  have he : log 2 ≤ log B := log_le_log (by norm_num) (by
    unfold B
    rw [pow_succ (2:ℝ) (r+2)]
    exact (le_mul_of_one_le_left (by norm_num) (one_le_pow₀ (by norm_num))))
  have hhalf : exp ((x.a:ℝ)*v 0) ≤ 1/2 := by
    rw [one_div,← exp_log (by norm_num : (0:ℝ) < 2),← exp_neg]
    have hh := mul_nonneg (show 0 ≤ 2*(r+2:ℝ) by positivity) (zero_le_one.trans hl)
    exact exp_le_exp.mpr (by linarith only [hL,he,hh])
  refine ⟨hhalf,(mul_le_mul_of_nonneg_right h₂ (exp_pos _).le).trans ?_⟩
  rw [← exp_log hB₀,← exp_log x.a_pos,← exp_nat_mul,← exp_add,← exp_add,exp_le_one_iff]
  push_cast
  rw [exp_log x.a_pos]
  linarith only [hL]

end
end Foulkes.FixedScale.ShiftSparse
