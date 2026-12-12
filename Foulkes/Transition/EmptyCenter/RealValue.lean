import Foulkes.Transition.EmptyCenter.Basic
import Foulkes.Transition.CountProfile

namespace Foulkes.FixedScale.Transition.EmptyCenter

open Finset Real Spatial
open scoped Classical
noncomputable section

variable {r : ℕ}

private theorem potential_base {z : ℝ} (hz : z < 0) :
    potential (z:ℂ) = (binaryPotential z:ℂ) := by
  rw [potential,binaryPotential,Complex.ofReal_neg,
    Complex.ofReal_log (sub_nonneg.mpr (exp_le_one_iff.mpr hz.le))]
  simp only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_exp]

private theorem endpointPressure_base (d n : ℕ) (s ξ : ℝ) (v : Fin (r+2) → ℝ)
    (hv : ∀ i, v i < 0) (hs : s < (n:ℝ)+1) (hξ : ξ ≤ 0) :
    endpointPressure d n s ξ (base v) =
      ((axisLogReal (v 0) d n s+positiveCountPressure d (fun i => exp (v i)) ξ:ℝ):ℂ) := by
  have ha : axisSum d n s (fun k => potential ((base v 0)*k)) = (axisLogReal (v 0) d n s:ℂ) := by
    rw [axisLogReal_eq_binaryPotential,Complex.ofReal_sum]
    unfold axisSum
    apply sum_congr rfl
    intro i _
    dsimp only
    have h₁ : 0 < ((i:ℝ)+1) := by positivity
    have h₂ : 0 < (n:ℝ)+i-s+1 := by linarith only [hs,Nat.cast_nonneg (α:=ℝ) i]
    rw [show base v 0*((i:ℂ)+1) = ((v 0*((i:ℝ)+1):ℝ):ℂ) by
      simp only [base,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_natCast]]
    rw [show base v 0*((n:ℂ)+i+1-s) = ((v 0*((n:ℝ)+i-s+1):ℝ):ℂ) by
      unfold base; push_cast; ring]
    rw [potential_base (mul_neg_of_neg_of_pos (hv 0) h₁),
      potential_base (mul_neg_of_neg_of_pos (hv 0) h₂),Complex.ofReal_sub]
  have hp :
      (∑ i : PositiveAlphabet r d, potential (ξ+spatialLog i (base v))) =
        (positiveCountPressure d (fun i => exp (v i)) ξ:ℂ) := by
    rw [positiveCountPressure,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [spatialLog_base,← Complex.ofReal_add,potential_base
      (add_neg_of_nonpos_of_neg hξ (positiveSpatialLog_neg v hv i)),
      binaryPotential,exp_add,exp_positiveSpatialLog]
  rw [endpointPressure,ha,hp,Complex.ofReal_add]

theorem mixedPressure_base (q : Configuration r) (t s ξ : ℝ) (v : Fin (r+2) → ℝ)
    (hv : ∀ i, v i < 0) (hs : s < (q.a:ℝ)+1) (hξ : ξ ≤ 0) :
    mixedPressure q t s ξ (base v) =
      ((mixedAxisPressure q (v 0) t s+mixedColorPressure q t (fun i => exp (v i)) ξ:ℝ):ℂ) := by
  have hu : (q.a:ℝ) ≤ q.b := Nat.cast_le.mpr q.a_le_b
  rw [mixedPressure,endpointPressure_base _ _ _ _ _ hv (by linarith) hξ,
    endpointPressure_base _ _ _ _ _ hv hs hξ]
  simp only [mixedAxisPressure,mixedColorPressure,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_sub,Complex.ofReal_one]
  ring

end
end Foulkes.FixedScale.Transition.EmptyCenter
