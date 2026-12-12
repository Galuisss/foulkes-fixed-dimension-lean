import Foulkes.Transition.CurveMoments
import Mathlib.Analysis.Calculus.MeanValue

namespace Foulkes.FixedScale.Transition

open Finset
open scoped BigOperators Classical
noncomputable section

private theorem norm_sub_linear_le_of_secondDeriv {F G H : ℂ → ℂ} {R V : ℝ} (hR : 0 ≤ R)
    (hF : ∀ z ∈ Metric.closedBall (0:ℂ) R, HasDerivAt F (G z) z)
    (hG : ∀ z ∈ Metric.closedBall (0:ℂ) R, HasDerivAt G (H z) z)
    (hH : ∀ z ∈ Metric.closedBall (0:ℂ) R, ‖H z‖ ≤ V)
    {w : ℂ} (hw : ‖w‖ ≤ R) : ‖F w-F 0-G 0*w‖ ≤ V*‖w‖^2 := by
  let f (z : ℂ) := F z-G 0*z
  have hdiff (z : ℂ) (hz : z ∈ Metric.closedBall (0:ℂ) ‖w‖) : HasDerivAt f (G z-G 0) z := by
    have h := hF z (Metric.closedBall_subset_closedBall hw hz)
    convert h.sub ((hasDerivAt_id z).const_mul (G 0)) using 1
    · rfl
    · simp only [mul_one]
  have hbound (z : ℂ) (hz : z ∈ Metric.closedBall (0:ℂ) ‖w‖) : ‖G z-G 0‖ ≤ V*‖w‖ := by
    have hv : 0 ≤ V := (norm_nonneg _).trans (hH 0 (Metric.mem_closedBall_self hR))
    have hb := (convex_closedBall (0:ℂ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hG t ht).hasDerivWithinAt) hH
      (Metric.mem_closedBall_self hR) (Metric.closedBall_subset_closedBall hw hz)
    exact (by simpa only [sub_zero] using hb : ‖G z-G 0‖ ≤ V*‖z‖).trans
      (mul_le_mul_of_nonneg_left (by simpa using hz) hv)
  have hfinal := (convex_closedBall (0:ℂ) ‖w‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hdiff z hz).hasDerivWithinAt) hbound
    (Metric.mem_closedBall_self (norm_nonneg w))
    (show w ∈ Metric.closedBall (0:ℂ) ‖w‖ by simp)
  simpa only [f,mul_zero,sub_zero,sub_right_comm,pow_two,mul_assoc] using hfinal

private def shiftedAtom (a w : ℂ) : ℂ := a*Complex.exp w

private theorem shiftedAtom_norm_le {a w : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R) :
    ‖shiftedAtom a w‖ ≤ ‖a‖*Real.exp R := by
  rw [shiftedAtom,norm_mul]
  exact mul_le_mul_of_nonneg_left ((Complex.norm_exp_le_exp_norm w).trans
    (Real.exp_le_exp.mpr hw)) (norm_nonneg a)

private theorem hasDerivAt_negLog_shiftedAtom {a w : ℂ} (hw : ‖shiftedAtom a w‖ < 1) :
    HasDerivAt (fun w => -Complex.log (1-shiftedAtom a w))
      (shiftedAtom a w/(1-shiftedAtom a w)) w := by
  have hz : 1-shiftedAtom a w ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_of_norm_lt_one (z := -shiftedAtom a w)
    simpa only [norm_neg] using hw
  have ha : HasDerivAt (shiftedAtom a) (shiftedAtom a w) w :=
    (Complex.hasDerivAt_exp w).const_mul a
  have he := ((Complex.hasDerivAt_log hz).comp w (ha.const_sub 1)).neg
  change HasDerivAt (fun v => -Complex.log (1-shiftedAtom a v))
    (-((1-shiftedAtom a w)⁻¹*(-shiftedAtom a w))) w at he
  simpa only [div_eq_mul_inv,mul_neg,neg_neg,mul_comm] using he

private theorem hasDerivAt_mean_shiftedAtom {a w : ℂ} (hw : ‖shiftedAtom a w‖ < 1) :
    HasDerivAt (fun w => shiftedAtom a w/(1-shiftedAtom a w))
      (shiftedAtom a w/(1-shiftedAtom a w)^2) w := by
  have hz : 1-shiftedAtom a w ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h,norm_one] at hw
    exact (lt_irrefl 1 hw)
  have ha : HasDerivAt (shiftedAtom a) (shiftedAtom a w) w :=
    (Complex.hasDerivAt_exp w).const_mul a
  convert ha.div (ha.const_sub 1) hz using 1
  ring

private theorem norm_secondDeriv_shiftedAtom_le (a : ℂ) {w : ℂ} {R : ℝ} (hw : ‖w‖ ≤ R)
    (ha : ‖a‖*Real.exp R < 1) :
    ‖shiftedAtom a w/(1-shiftedAtom a w)^2‖ ≤
      (‖a‖*Real.exp R)/(1-‖a‖*Real.exp R)^2 := by
  have hA := shiftedAtom_norm_le (a:=a) hw
  have hB : 1-‖a‖*Real.exp R ≤ ‖1-shiftedAtom a w‖ := by
    have h := norm_sub_norm_le (1:ℂ) (shiftedAtom a w)
    rw [norm_one] at h
    linarith only [h,hA]
  rw [norm_div,norm_pow]
  exact div_le_div₀ (by positivity) hA (pow_pos (sub_pos.mpr ha) _)
    (pow_le_pow_left₀ (sub_nonneg.mpr ha.le) hB _)

/-- The complex mean is the first derivative of the positive-color
pressure when the log-count radius varies. -/
def complexPositiveCountMean {r : ℕ} (d : ℕ) (u : Fin (r+2) → ℂ) (z : ℂ) : ℂ :=
  ∑ i : PositiveAlphabet r d, z*positiveWeight u i/(1-z*positiveWeight u i)

theorem complexPositiveCountPressure_hasDerivAt_logShift {r d : ℕ}
    (u : Fin (r+2) → ℂ) (z w : ℂ)
    (ha : ∀ i : PositiveAlphabet r d, ‖(z*Complex.exp w)*positiveWeight u i‖ < 1) :
    HasDerivAt (fun v => complexPositiveCountPressure d u (z*Complex.exp v))
      (complexPositiveCountMean d u (z*Complex.exp w)) w := by
  unfold complexPositiveCountPressure complexPositiveCountMean
  apply HasDerivAt.fun_sum
  intro i _
  have he := hasDerivAt_negLog_shiftedAtom (a:=z*positiveWeight u i) (w:=w)
    (by simpa only [shiftedAtom,mul_right_comm z] using ha i)
  convert he using 1
  · funext v
    rw [shiftedAtom,mul_right_comm z]
  · rw [shiftedAtom,mul_right_comm z]

/-- The complex count pressure, centered by its complex mean, has a
quadratic bound with exactly the radial geometric-variance cost. -/
theorem norm_complexPositiveCountPressure_sub_linear_le {r d : ℕ}
    (u : Fin (r+2) → ℂ) (z : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (ha : ∀ i : PositiveAlphabet r d, ‖z*positiveWeight u i‖*Real.exp R < 1)
    {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖complexPositiveCountPressure d u (z*Complex.exp w)-complexPositiveCountPressure d u z -
        complexPositiveCountMean d u z*w‖ ≤
      (∑ i : PositiveAlphabet r d, (‖z*positiveWeight u i‖*Real.exp R)/
        (1-‖z*positiveWeight u i‖*Real.exp R)^2)*‖w‖^2 := by
  let a (i : PositiveAlphabet r d) := z*positiveWeight u i
  let F (v : ℂ) := ∑ i, -Complex.log (1-shiftedAtom (a i) v)
  let G (v : ℂ) := ∑ i, shiftedAtom (a i) v/(1-shiftedAtom (a i) v)
  let H (v : ℂ) := ∑ i, shiftedAtom (a i) v/(1-shiftedAtom (a i) v)^2
  have hadd (v : ℂ) (hv : v ∈ Metric.closedBall (0:ℂ) R) (i : PositiveAlphabet r d) :
      ‖shiftedAtom (a i) v‖ < 1 := (shiftedAtom_norm_le (by simpa using hv)).trans_lt (ha i)
  have hF (v : ℂ) (hv : v ∈ Metric.closedBall (0:ℂ) R) : HasDerivAt F (G v) v :=
    HasDerivAt.fun_sum fun i _ => hasDerivAt_negLog_shiftedAtom (hadd v hv i)
  have hG (v : ℂ) (hv : v ∈ Metric.closedBall (0:ℂ) R) : HasDerivAt G (H v) v :=
    HasDerivAt.fun_sum fun i _ => hasDerivAt_mean_shiftedAtom (hadd v hv i)
  have hH (v : ℂ) (hv : v ∈ Metric.closedBall (0:ℂ) R) : ‖H v‖ ≤
      ∑ i : PositiveAlphabet r d, (‖a i‖*Real.exp R)/(1-‖a i‖*Real.exp R)^2 :=
    (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
      norm_secondDeriv_shiftedAtom_le (a i) (by simpa using hv) (ha i))
  have h := norm_sub_linear_le_of_secondDeriv hR hF hG hH hw
  have hFw : F w = complexPositiveCountPressure d u (z*Complex.exp w) := by
    simp only [F,complexPositiveCountPressure,shiftedAtom,a,mul_right_comm z]
  have hF0 : F 0 = complexPositiveCountPressure d u z := by
    simp only [F,complexPositiveCountPressure,shiftedAtom,a,Complex.exp_zero,mul_one]
  have hG0 : G 0 = complexPositiveCountMean d u z := by
    simp only [G,complexPositiveCountMean,shiftedAtom,a,Complex.exp_zero,mul_one]
  rwa [hFw,hF0,hG0] at h

end
end Foulkes.FixedScale.Transition
