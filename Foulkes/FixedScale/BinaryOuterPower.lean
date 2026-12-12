import Foulkes.FixedScale.BinaryContourTail
import Foulkes.FixedScale.BinaryScaleRates

open scoped BigOperators

namespace Foulkes.FixedScale

/-- The actual zero-color contour estimate, with each admissible
positive-color group, saves any requested fixed power at the
logarithmic arc cutoff. -/
theorem binaryCommonHeadValue_outer_power :
    ∃ B k : ℝ, 0 < B ∧ 0 < k ∧ ∀ {K d n i j q : ℕ} {a M β θ : ℝ},
      1 ≤ a → 4 ≤ M → M ≤ a → M ≤ d → M ≤ n → d ≤ 2*n → n ≤ 2*d →
      (K : ℝ) ≤ M/2 → 0 ≤ β → β*M ≤ 4 →
      (((d+n : ℕ) : ℝ) ≤ binaryCompactDiameter*M ∨ binaryWideTilt ≤ β*M) →
      ((q+10 : ℕ) : ℝ)*Real.log a ≤ k*M →
      ((q+10 : ℕ) : ℝ)*Real.log a ≤ k*(Real.log a)^4 →
      binaryInnerRadius a M ≤ |θ| → |θ| ≤ Real.pi →
      ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ rows : BinarySmallShapes K,
      ‖binaryCommonHeadValue d n m rows β θ‖ ≤
        (B/a^(q+9))*‖binaryCommonHeadValue d n m rows β 0‖ := by
  have hA : 0 < binaryCompactDiameter := by linarith only [binaryCompactDiameter_lower]
  obtain ⟨B,k,hB,hk,h⟩ := binaryCommonHeadValue_outerArc hA (by norm_num : (0 : ℝ) ≤ 4)
    binaryWideTilt_pos (by norm_num : (0 : ℝ) < 1/6) (by norm_num)
  refine ⟨B,k,hB,hk,?_⟩
  intro K d n i j q a M β θ ha hM hMa hMd hMn hdn hnd hKM hβ hβM hreg hMlog hlog hθ hπ m hm rows
  let z := n-∑ v, m v
  have hMp : 0 < M := by linarith only [hM]
  have hd : 0 < d := by exact_mod_cast hMp.trans_le hMd
  have hslots := binaryZeroColor_slots hMn hKM hdn hm
  have hz : 0 < z := by exact_mod_cast (show (0 : ℝ) < z from (by positivity : 0 < M/2).trans_le hslots.1)
  have hMd' : M ≤ (d+z : ℕ) := hMd.trans (by exact_mod_cast Nat.le_add_right d z)
  have hhalf : (z : ℝ) ≤ (1-(1/6 : ℝ))*(d+z : ℕ) := by
    have hh : (z : ℝ) ≤ 2*d := by exact_mod_cast ((Nat.sub_le _ _).trans hnd : z ≤ 2*d)
    push_cast
    linarith only [hh,Nat.cast_nonneg d (α := ℝ)]
  have hreg' : (((d+z : ℕ) : ℝ) ≤ binaryCompactDiameter*M ∨ binaryWideTilt ≤ β*M) :=
    hreg.imp_left (fun h ↦ (by exact_mod_cast Nat.add_le_add_left (Nat.sub_le n (∑ v, m v)) d :
      ((d+z : ℕ) : ℝ) ≤ (d+n : ℕ)).trans h)
  have ht := h (m := m) (rows := rows) hM hβ hβM hπ hd hz hMd' hslots.2 hhalf hreg'
  have hPow := binaryOuterArc_decay_le_rpow (N := (q+10 : ℕ)) ha hMp hk hMlog hlog hθ
  have ha' : 0 < a := zero_lt_one.trans_le ha
  rw [Real.rpow_neg ha'.le,Real.rpow_natCast] at hPow
  have hsqrt : Real.sqrt M ≤ a := (Real.sqrt_le_left ha'.le).2
    (hMa.trans (by nlinarith only [mul_nonneg ha'.le (show 0 ≤ a-1 by linarith only [ha])]))
  refine ht.trans ?_
  calc
    _ ≤ B*a*‖binaryCommonHeadValue d n m rows β 0‖*(a^(q+10))⁻¹ := by gcongr
    _ = _ := by rw [show q+10 = (q+9)+1 by omega,pow_succ]; field_simp [ha'.ne']

end Foulkes.FixedScale
