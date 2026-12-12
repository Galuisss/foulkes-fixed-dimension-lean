import Foulkes.Transition.ActiveGap
import Foulkes.Transition.Scales

namespace Foulkes.FixedScale.Transition

open Finset Real Filter Topology
open scoped BigOperators
noncomputable section

/-- A sublogarithmic integrated axis count makes the distance to the
singular count radius larger than every fixed negative power of a. -/
theorem countGap_eventually_rpow_le
    (a : ℕ → ℕ) (ha : Tendsto a atTop atTop)
    (v z M : ℕ → ℝ) (d : ℕ → ℕ)
    (haxis : ∀ᶠ n in atTop, v n < 0 ∧ 0 ≤ z n ∧ z n < 1 ∧
      (∑ j ∈ range (d n+1), axisMean (exp (v n)) (z n) j) ≤ M n)
    (hhead : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ 1-z n*exp (v n)^d n)
    (hsmall : Tendsto (fun n => (-v n)*M n/log (a n)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (a n:ℝ)^(-ε) ≤ 1-z n := by
  obtain ⟨c,hc,hc'⟩ := hhead
  have halim : Tendsto (fun n => (a n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
  have hlog := tendsto_log_atTop.comp halim
  have hL : ∀ᶠ n in atTop, max 1 (-log c/(ε/2)) ≤ log (a n) :=
    (tendsto_atTop.mp hlog) _
  have hM := hsmall.eventually_lt_const (show 0 < ε/2 by positivity)
  have ha1 : ∀ᶠ n in atTop, 1 ≤ a n := (tendsto_atTop.mp ha) 1
  filter_upwards [haxis,hc',hL,hM,ha1] with n hn hc' hL hM ha1
  obtain ⟨hv,hz,hz',haxis⟩ := hn
  have hLpos : 0 < log (a n) := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have hlogc := (div_le_iff₀ (show 0 < ε/2 by positivity)).mp ((le_max_right _ _).trans hL)
  have hMass := (div_lt_iff₀ hLpos).mp hM
  have hpow : (a n:ℝ)^(-ε) ≤ c*exp (v n*M n) := by
    have ha0 : (0:ℝ) < a n := by exact_mod_cast (zero_lt_one.trans_le ha1)
    rw [rpow_def_of_pos ha0, ← exp_log hc, ← exp_add]
    exact exp_le_exp.mpr (by linarith only [hlogc,hMass])
  have hcount := countGap_lower (exp_pos _) (exp_lt_one_iff.mpr hv) hz hz' (d n) haxis
  rw [log_exp] at hcount
  exact hpow.trans ((mul_le_mul_of_nonneg_right hc' (exp_pos _).le).trans hcount)

end
end Foulkes.FixedScale.Transition
