import Foulkes.FixedScale.Transition
import Foulkes.Transition.PressureShell

namespace Foulkes.FixedScale.Transition

open Finset Real
open scoped BigOperators
noncomputable section

/-- The error in replacing the axis count by its logarithmic integral is
at most the contribution of the empty part. -/
theorem axisMean_log_gap {x z : ℝ} (hx : 0 < x) (hx' : x < 1) (hz : 0 ≤ z)
    (hz' : z < 1) (d : ℕ) :
    let D := (-log x)*(∑ i ∈ range (d+1), axisMean x z i) -
      (log (1-z*x^d)-log (1-z))
    0 ≤ D ∧ D ≤ (-log x)*z/(1-z) := by
  have hm (i : ℕ) : 0 ≤ axisMean x z i := by
    unfold axisMean
    have hpow := pow_le_one₀ hx.le hx'.le (n:=i)
    have h := (mul_le_of_le_one_right hz hpow).trans_lt hz'
    exact div_nonneg (mul_nonneg hz (pow_nonneg hx.le _)) (sub_pos.mpr h).le
  have hl : 0 ≤ -log x := neg_nonneg.mpr (log_neg hx hx').le
  obtain ⟨h₁,h₂⟩ := axisMean_sum_log_bounds hx hx' hz hz' d
  constructor
  · rw [sub_nonneg]
    exact h₂.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ _)) (fun i _ _ => hm i)) hl)
  · rw [sum_range_succ']
    simp only [axisMean,pow_zero,mul_one] at *
    rw [mul_add,mul_div_assoc']
    linarith only [h₁]

/-- Exponentiating the lower axis-count estimate keeps the exact count
dependence of the positive distance from the singular radius. -/
theorem countGap_lower {x z M : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hz : 0 ≤ z) (hz' : z < 1) (d : ℕ)
    (hM : (∑ i ∈ range (d+1), axisMean x z i) ≤ M) :
    (1-z*x^d)*exp (log x*M) ≤ 1-z := by
  have h₁ := (axisMean_log_gap hx hx' hz hz' d).1
  have h₂ := mul_le_mul_of_nonneg_left hM (neg_nonneg.mpr (log_neg hx hx').le)
  have he : log (1-z*x^d) + log x*M ≤ log (1-z) := by linarith only [h₁,h₂]
  have hpos : 0 < 1-z*x^d := sub_pos.mpr
    ((mul_le_of_le_one_right hz (pow_le_one₀ hx.le hx'.le)).trans_lt hz')
  have h := exp_le_exp.mpr he
  rw [exp_add,exp_log hpos,exp_log (sub_pos.mpr hz')] at h
  exact h

private theorem axisShell_sum_bound {x z : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    (∑ h ∈ Ico (a+1) (b+1), axisShell x z h) ≤
      z*x^(a+1)*(1-x^(b-a))/((1-x)*(1-z*x^(a+1))) := by
  have hj : z*x^(a+1) < 1 :=
    (mul_le_of_le_one_left (pow_nonneg hx.le _) hz').trans_lt
      (pow_lt_one₀ hx.le hx' (Nat.succ_ne_zero a))
  calc
    _ ≤ ∑ h ∈ Ico (a+1) (b+1), z*x^h/(1-z*x^(a+1)) := by
      apply sum_le_sum
      intro h hh
      have hpow := pow_le_pow_of_le_one hx.le hx'.le (mem_Ico.mp hh).1
      have hq := mul_le_mul_of_nonneg_left hpow hz
      have h0 : 0 ≤ z*x^h := mul_nonneg hz (pow_nonneg hx.le _)
      have he := (log_one_sub_difference h0 (hq.trans_lt hj)).2
      simp only [axisShell,sub_zero,log_one,zero_sub] at he ⊢
      exact he.trans (div_le_div_of_nonneg_left h0 (sub_pos.mpr hj) (sub_le_sub_left hq _))
    _ = _ := by
      rw [← sum_div,← mul_sum,geometric_shell_sum hx'.ne hab]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

/-- The full pressure increment, including the zero-color shell, has
an explicit geometric upper bound. -/
theorem pressure_degree_increment_bound {r a b : ℕ} (hab : a ≤ b)
    {ξ : ℝ} (hξ : ξ ≤ 0) (v : Fin (r+2) → ℝ) (hv : v 0 = 0)
    (hx : v (Fin.succ 0) < 0) (hq : ∀ i : Fin r, v i.succ.succ < v (Fin.succ 0)) :
    let x := exp (v (Fin.succ 0))
    let z := exp ξ
    discretePressure (exp ∘ v) b z-discretePressure (exp ∘ v) a z ≤
      z*x^(a+1)*(1-x^(b-a))/((1-x)*(1-z*x^(a+1))) * ∏ i, (1-colorRatios v i)⁻¹ := by
  dsimp only
  rw [pressure_degree_increment hab ξ v hv,sum_add_distrib]
  have ha := axisShell_sum_bound (exp_pos _) (exp_lt_one_iff.mpr hx) (exp_pos ξ).le
    (exp_le_one_iff.mpr hξ) hab
  have hp := positiveColorShell_sum_bound (exp_pos _) (exp_lt_one_iff.mpr hx) (exp_pos ξ).le
    (exp_le_one_iff.mpr hξ) (colorRatios v) (fun i => (exp_pos _).le)
    (fun i => exp_lt_one_iff.mpr (sub_neg.mpr (hq i))) hab
  exact (add_le_add ha hp).trans_eq (by ring)

/-- A shell budget stated in real saddle radii implies the whole-interval
shell control used by the active comparison. -/
theorem whole_of_pressure_budget {r a b n : ℕ} (s : CountSaddles r) (hab : a ≤ b)
    {δ ξ : ℝ} (hξ : ξ ≤ 0) (v : Fin (r+3) → ℝ) (hv : v 0 = 0)
    (hx : v (Fin.succ 0) < 0) (hq : ∀ i : Fin (r+1), v i.succ.succ < v (Fin.succ 0))
    (hy : (s.point n a).y = exp ∘ v) (ht : (s.point n a).t = exp ξ)
    (hmin : s.value a b ≤ (s.point n a).objective a b s.weight)
    (budget : let x := exp (v (Fin.succ 0)); let z := exp ξ
      z*x^(a+1)*(1-x^(b-a))/((1-x)*(1-z*x^(a+1))) * (∏ i, (1-colorRatios v i)⁻¹) + δ ≤
        ((n:ℝ)-a)*(-ξ)) : s.ShellControl a b n δ := by
  apply CountSaddles.ShellControl.whole hmin
  dsimp only
  rw [hy,ht,log_exp]
  exact (add_le_add_left (pressure_degree_increment_bound hab hξ v hv hx hq) δ).trans budget

end
end Foulkes.FixedScale.Transition
