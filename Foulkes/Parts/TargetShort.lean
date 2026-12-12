import Foulkes.Parts.PartSeries

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

noncomputable section

variable {r : ℕ}

theorem smallTail_data (x : Configuration r) (j : ℕ) (hj : x.a ≤ j) (hm : j < x.second)
    (hshort : 3 * (x.second - (j + 1) + x.tail) < x.a) :
    j + 1 ≤ x.tailSize ∧
    x.tailSize - (j + 1) = x.second - (j + 1) + x.tail ∧
    (x.tailSize - (j + 1)) + x.tail ≤ j + 1 ∧
    (x.tailSize - (j + 1)) + 1 ≤ x.a := by
  have he : x.tailSize = x.second + x.tail := by
    rw [Configuration.tailSize, Fin.sum_univ_succ, Configuration.tail]
  omega

/-- The finite extraction realizing the short-tail uncapped target formula. -/
theorem targetLayers_short_eq (x : Configuration r) (j : ℕ) (hj : x.a ≤ j) (hm : j < x.second)
    (hshort : 3 * (x.second - (j + 1) + x.tail) < x.a) :
    targetLayers x j =
      ((radialRegrade (r + 1) (E (r + 2) x.tailSize) *
          shiftedTailProduct (r + 1) (j + 1) x.tailSize * tailAlternant (r + 1)).coeff
        (shiftedReadExponent (j + 1) (fun i => x.rows i.succ)) : ℤ) := by
  let μ : Fin (r + 2) → ℕ := fun i => x.rows i.succ
  let D := x.tailSize - (j + 1)
  obtain ⟨hn, _, hc, hd⟩ := smallTail_data x j hj hm hshort
  rw [targetLayers, ← nonsingleton_layers (r + 2) x.a (j + 1) (by have := x.a_ge_two; omega)]
  unfold read
  apply congrArg (fun z : ℤ => (z : ℝ))
  change (((∏ i : Fin (r + 1 + 1), (1 - X i)) *
      PowerSeries.coeff (j + 1) (nonemptyParts (r + 1 + 1) x.a) *
      stripAlternant (weightStaircase (r + 1 + 1))).coeff (stripExponent (youngShifted μ))) = _
  rw [coeff_nonemptyParts_drop_size μ x.a_ge_two hn hc hd (by omega : D + 1 ≤ x.tailSize)]
  symm
  have h := radialRegrade_E_agree_ordinaryPartProduct (r + 1) x.tailSize
  have h₁ : AgreeThrough (radialGrade (r + 1)) x.tailSize
      (shiftedTailProduct (r + 1) (j + 1) x.tailSize)
      (shiftedTailProduct (r + 1) (j + 1) x.tailSize) := fun _ _ => rfl
  have h₂ : AgreeThrough (radialGrade (r + 1)) x.tailSize (tailAlternant (r + 1))
      (tailAlternant (r + 1)) := fun _ _ => rfl
  exact ((h.mul h₁).mul h₂) (show D ≤ x.tailSize from Nat.sub_le _ _)

end
end Foulkes.FixedScale.Parts
