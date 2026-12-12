import Foulkes.Transition.ActiveUpper.Comparison

namespace Foulkes.FixedScale.Transition.ActiveUpper

open Finset Real Parts Spatial ActiveGapReal

noncomputable section

/-- Explicit fixed-dimensional logarithmic prefactor for the source. -/
def upperLogConstant (r : ℕ) : ℝ :=
  log ((r+2).factorial:ℝ)+(2*(r:ℝ)+5)*log 2+(r+3:ℝ)

theorem upperCost_le_log {r : ℕ} (q : Configuration r) (hlog : 1 ≤ log q.a) :
    upperCost r q.a ≤ upperLogConstant r * log q.a := by
  have ha : 1 ≤ (q.a:ℝ) := by exact_mod_cast (show 1 ≤ q.a from (by have := q.a_ge_two; omega))
  have h := log_le_log (show 0 < (q.a:ℝ)+1 by positivity) (show (q.a:ℝ)+1 ≤ 2*q.a by linarith only [ha])
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) q.a_pos.ne'] at h
  have hF : 0 ≤ log ((r+2).factorial:ℝ)+(2*(r:ℝ)+5)*log 2 := by
    have h₁ : 0 ≤ log ((r+2).factorial:ℝ) := log_nonneg (by exact_mod_cast Nat.factorial_pos _)
    have h₂ : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
    positivity
  have ht := mul_le_mul_of_nonneg_left hlog hF
  have hs := mul_le_mul_of_nonneg_left h (show 0 ≤ (r+3:ℝ) by positivity)
  unfold upperLogConstant upperCost
  linarith only [ht,hs]

/-- A shortened target gives the full strict comparison once the
same-point pressure gain pays for the two logarithmic factors. -/
theorem strict_of_same_point_gain {r : ℕ} (q : Configuration r) (hq : q.Legal)
    {n : ℕ} (hn : q.a ≤ n) (hn' : n ≤ q.b) {u : ℝ} (hu : u ≤ 0) {v : Fin (r+2) → ℝ}
    (hv : ∀ i, v i < 0) (hanti : Antitone v) {C : ℝ}
    (hlog : 1 ≤ log q.a)
    (hTarget : exp (finiteAction q n q.a u v-C*log q.a) ≤ q.M n q.a)
    (hGain : (upperLogConstant r+C)*log q.a <
      ((n:ℝ)-q.a)*(-u)-(finitePressure q.b u v-finitePressure q.a u v)) :
    q.sourceMultiplicity < q.targetMultiplicity := by
  have h := M_source_le_exp_at_target q hq n hu hv hanti
  refine lt_of_le_of_lt h (lt_of_lt_of_le (exp_lt_exp.mpr ?_) (hTarget.trans ?_))
  · linarith only [hGain,upperCost_le_log q hlog]
  · exact (q.M_mono hq hn hn').trans_eq q.M_target

/-- In the distant regime the width tail may consume up to half of the
count increase. The remaining gain dominates both polynomial factors. -/
theorem strict_of_half_budget {r : ℕ} (q : Configuration r) (hq : q.Legal)
    {n : ℕ} (hn : q.a ≤ n) (hn' : n ≤ q.b) {u : ℝ} (hu : u ≤ 0) {v : Fin (r+2) → ℝ}
    (hv : ∀ i, v i < 0) (hanti : Antitone v) {C : ℝ}
    (hlog : 1 ≤ log q.a)
    (hTarget : exp (finiteAction q n q.a u v-C*log q.a) ≤ q.M n q.a)
    (hBudget : finitePressure q.b u v-finitePressure q.a u v ≤ ((n:ℝ)-q.a)*(1-exp u)/2)
    (hGain : (upperLogConstant r+C)*log q.a < ((n:ℝ)-q.a)*(1-exp u)/2) :
    q.sourceMultiplicity < q.targetMultiplicity := by
  apply strict_of_same_point_gain q hq hn hn' hu hv hanti hlog hTarget
  have hδ : 1-exp u ≤ -u := by linarith only [add_one_le_exp u]
  have hN : 0 ≤ (n:ℝ)-q.a := sub_nonneg.mpr (Nat.cast_le.mpr hn)
  have hh := mul_le_mul_of_nonneg_left hδ hN
  linarith only [hh,hBudget,hGain]

end
end Foulkes.FixedScale.Transition.ActiveUpper
