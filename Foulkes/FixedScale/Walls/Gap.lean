import Foulkes.FixedScale.Walls.Product

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Real Walls
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A R : ℝ}
    {i j : Fin (r+3)}

/-- Ratio of the gap to the natural complex radius, truncated at R. -/
def smallFactor (R : ℝ) (e : Fin (r+3) × Fin (r+3)) :=
  min R (dividedGap z.v z.inverseLength e)

theorem gap_growth (i j : Fin (r+3)) :
    exp (z.v i)*(z.v i-z.v j) ≤ z.gap i j * (1+(z.v i-z.v j)) := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z.v i-z.v j)) (exp_pos (z.v j)).le
  rw [← exp_add,add_sub_cancel] at he
  unfold gap
  linarith only [he]

theorem smallFactor_pos (h : z.Regular A) (hR : 0 < R) (hij : i < j) :
    0 < z.smallFactor R (i,j) :=
  lt_min hR (div_pos (sub_pos.mpr (z.v_strict h hij)) (z.inverseLength_pos j))

theorem gap_compensate (h : z.Regular A) (hR : 0 < R) (hij : i < j) :
    z.pairScale i j*z.smallFactor R (i,j) ≤ (1+2*R)*z.gap i j := by
  let a := z.smallFactor R (i,j)
  have ha : a ≤ R := min_le_left _ _
  have hb : a*z.inverseLength j ≤ z.v i-z.v j :=
    (le_div_iff₀ (z.inverseLength_pos _)).mp (min_le_right _ _)
  have hc : a*z.inverseLength j ≤ R :=
    (mul_le_of_le_one_right (z.smallFactor_pos h hR hij).le (z.inverseLength_le j)).trans ha
  have hd := (z.gap_growth i j)
  have ht : exp (z.v j)*(z.v i-z.v j) ≤ z.gap i j := by
    unfold gap at *; linarith only [hd]
  have hg := z.gap_pos h hij
  change (z.gap i j + exp (z.v i)*z.inverseLength j)*a ≤ _
  have he : exp (z.v i) = z.gap i j + exp (z.v j) := by unfold gap; ring
  rw [he]
  linarith only [ht,mul_le_mul_of_nonneg_left hb (exp_pos (z.v j)).le,
    mul_le_mul_of_nonneg_left ha hg.le,mul_le_mul_of_nonneg_left hc hg.le]

def closePairs (R : ℝ) := (pairs (r+3)).filter
    (fun e => dividedGap z.v z.inverseLength e ≤ R)

def wallCost (r : ℕ) (R : ℝ) := ((1+2*R)/R)^(pairs (r+3)).card

theorem compensate (h : z.Regular A) (hR : 0 < R) :
    z.reference * (∏ e ∈ z.closePairs R, dividedGap z.v z.inverseLength e/R) ≤
      wallCost r R * z.leading := by
  have he : (∏ e ∈ z.closePairs R, dividedGap z.v z.inverseLength e/R) =
      ∏ e ∈ pairs (r+3), z.smallFactor R e/R := by
    rw [closePairs,prod_filter]
    apply prod_congr rfl
    intro e _
    by_cases hh : dividedGap z.v z.inverseLength e ≤ R
    · rw [ite_eq_left hh,smallFactor,min_eq_right hh]
    · rw [ite_eq_right hh,smallFactor,min_eq_left (le_of_not_ge hh),div_self hR.ne']
  rw [he,reference,← prod_mul_distrib,wallCost,leading,← prod_pairs z.gap,← prod_const,
    ← prod_mul_distrib]
  apply prod_le_prod₀
  · intro e he
    have hij := mem_pairs.mp he
    exact mul_nonneg (z.pairScale_pos h hij).le
      (div_nonneg (z.smallFactor_pos h hR hij).le hR.le)
  intro e he
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (z.gap_compensate h hR (mem_pairs.mp he)) hR.le

end
end Foulkes.FixedScale.LargeBox.Saddle
