import Foulkes.Transition.MediumInsertion
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Foulkes.FixedScale.Transition

open Real Finset Filter Topology
open scoped BigOperators
noncomputable section

/-- A positive width gap contributes at least its first geometric
term, so the insertion scale loses only a fixed power of a. -/
theorem insertionScale_rpow_le {v s C : ℝ} {a b : ℕ} (ha : 0 < a) (hab : a < b)
    (hv : v < 0) (hs : 0 ≤ s) (hC : (-v)*((a:ℝ)+1) ≤ C*log a) :
    (a:ℝ)^(-C) ≤
      exp (v*((a:ℝ)-s+1))*(1-exp v^(b-a))/(1-exp v) := by
  have hx := exp_lt_one_iff.mpr hv
  have hpow : exp v^(b-a) ≤ exp v := by
    simpa only [pow_one] using pow_le_pow_of_le_one (exp_pos v).le hx.le
      (show 1 ≤ b-a by omega)
  have hgeom : 1 ≤ (1-exp v^(b-a))/(1-exp v) :=
    (le_div_iff₀ (sub_pos.mpr hx)).mpr (by simpa only [one_mul] using sub_le_sub_left hpow 1)
  rw [rpow_def_of_pos (show (0:ℝ)<a by exact_mod_cast ha)]
  calc
    _ ≤ exp (v*((a:ℝ)+1)) := exp_le_exp.mpr (by linarith only [hC])
    _ ≤ exp (v*((a:ℝ)-s+1)) :=
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) hv.le)
    _ ≤ _ := by
      rw [← mul_div_assoc']
      exact le_mul_of_one_le_right (exp_pos _).le hgeom

end
end Foulkes.FixedScale.Transition
