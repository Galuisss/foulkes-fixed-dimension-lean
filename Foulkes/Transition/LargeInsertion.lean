import Foulkes.Transition.CountPressure

namespace Foulkes.FixedScale.Transition

open Finset Real
open scoped BigOperators
noncomputable section

private theorem exp_neg_mul_linear_le_half {c C B : ℝ} (hc : 0 < c)
    (hB : 1 ≤ B) (hlarge : 4*(1+2*C) ≤ c^2*B) :
    exp (-(c*B))*(1+2*C*B) ≤ 1/2 := by
  have h := Real.pow_div_factorial_le_exp (c*B) (by positivity) 2
  norm_num at h
  have hmul := mul_le_mul_of_nonneg_right h (exp_pos (-(c*B))).le
  rw [← exp_add,add_neg_cancel,exp_zero] at hmul
  have hP : 1+2*C*B ≤ (1+2*C)*B := by linarith only [hB]
  calc
    exp (-(c*B))*(1+2*C*B) ≤ exp (-(c*B))*((1+2*C)*B) :=
      mul_le_mul_of_nonneg_left hP (exp_pos _).le
    _ ≤ exp (-(c*B))*(c^2*B^2/4) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      have he := mul_le_mul_of_nonneg_right hlarge (zero_le_one.trans hB)
      linarith only [he]
    _ ≤ _ := by nlinarith only [hmul]

/-- In the large positive-color block, the true stationary insertion
is at least half the width-sensitive zero-color scale. -/
theorem actual_largeColor_countInsertion_ge_half {r a b : ℕ} (hab : a ≤ b) (v : Fin (r+3) → ℝ)
    (hv : v 0 = 0) (hx : v (Fin.succ 0) < 0)
    (hq : ∀ i : Fin (r+1), v i.succ.succ < v (Fin.succ 0))
    {ξ s c C B : ℝ} (hξ : ξ ≤ 0) (hs0 : 0 ≤ s) (hs : s < (a:ℝ)+1)
    (hc : 0 < c) (hC : 0 ≤ C) (hB : 1 ≤ B) (hlarge : 4*(1+2*C) ≤ c^2*B)
    (hS : c*B ≤ -(v (Fin.succ 0)*s))
    (hQ : (∏ i : Fin (r+1), (1-colorRatios v i)⁻¹) ≤ C*B)
    (hsmall : exp ξ*exp (v (Fin.succ 0))^(a+1) ≤ 1/2) :
    let w := v (Fin.succ 0)
    (exp (w*((a:ℝ)-s+1))*(1-exp w^(b-a))/(1-exp w))/2 ≤
      axisLogReal w a b s-axisLogReal w b a s -
        (positiveCountPressure b (fun i => exp (v i.succ)) ξ- positiveCountPressure a (fun i => exp (v i.succ)) ξ) := by
  dsimp only
  refine le_trans ?_ (actual_countInsertion_bound hab v hv hx hq hξ hs0 hs)
  let w := v (Fin.succ 0)
  let z := exp ξ
  let X := exp w
  let Q := ∏ i : Fin (r+1), (1-colorRatios v i)⁻¹
  let G := exp (w*((a:ℝ)-s+1))*(1-X^(b-a))/(1-X)
  change G/2 ≤ G*(1-exp (w*s)-z*exp (w*s)*(Q-1)/(1-z*X^(a+1)))
  have hX : X < 1 := exp_lt_one_iff.mpr hx
  have hG : 0 ≤ G := div_nonneg (mul_nonneg (exp_pos _).le
    (sub_nonneg.mpr (pow_le_one₀ (exp_pos _).le hX.le))) (sub_nonneg.mpr hX.le)
  have hz : z ≤ 1 := exp_le_one_iff.mpr hξ
  have hden : 0 < 1-z*X^(a+1) := by linarith only [hsmall]
  have hH : z*(Q-1)/(1-z*X^(a+1)) ≤ 2*C*B := by
    rw [div_le_iff₀ hden]
    have hQ' : z*(Q-1) ≤ C*B := by
      calc
        _ ≤ z*(C*B) := mul_le_mul_of_nonneg_left (by linarith only [hQ]) (exp_pos ξ).le
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hz
    have h := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 2*(1-z*X^(a+1)) by linarith only [hsmall])
      (show 0 ≤ C*B by positivity)
    linarith only [hQ',h]
  have hW : exp (w*s) ≤ exp (-(c*B)) := exp_le_exp.mpr (by linarith only [hS])
  have he : exp (w*s)*(1+z*(Q-1)/(1-z*X^(a+1))) ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_left (add_le_add_right hH 1) (exp_pos _).le).trans ?_
    exact (mul_le_mul_of_nonneg_right hW (by positivity)).trans (exp_neg_mul_linear_le_half hc hB hlarge)
  have h' : 1/2 ≤ 1-exp (w*s)*(1+z*(Q-1)/(1-z*X^(a+1))) := by linarith only [he]
  rw [show G/2=G*(1/2) by ring]
  apply mul_le_mul_of_nonneg_left _ hG
  convert h' using 1
  ring

end
end Foulkes.FixedScale.Transition
