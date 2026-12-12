import Foulkes.Transition.MixedSpatialLoad

namespace Foulkes.FixedScale.Transition

open Finset Real
open scoped BigOperators Classical
noncomputable section

private theorem binaryDensity_sub_tilt_le {v ξ : ℝ} (hv : v < 0) (hξ : ξ ≤ 0) :
    0 ≤ binaryDensity v-binaryDensity (ξ+v) ∧
    binaryDensity v-binaryDensity (ξ+v) ≤ (-ξ)*binaryCurvature v := by
  let q := exp v
  let z := exp ξ
  have hq₀ : 0 < q := exp_pos _
  have hq : q < 1 := exp_lt_one_iff.mpr hv
  have hz : z ≤ 1 := exp_le_one_iff.mpr hξ
  have h0 : 0 < 1-q := sub_pos.mpr hq
  have h1 : 1-q ≤ 1-z*q := sub_le_sub_left (mul_le_of_le_one_left hq₀.le hz) _
  have hp : 0 < 1-z*q := h0.trans_le h1
  have he : binaryDensity v-binaryDensity (ξ+v) = (q*(1-z))/((1-q)*(1-z*q)) := by
    rw [binaryDensity,binaryDensity,exp_add]
    change q/(1-q)-z*q/(1-z*q) = _
    have hp' : 1-q*z ≠ 0 := by simpa only [mul_comm q z] using hp.ne'
    field_simp [h0.ne',hp.ne',hp']
    ring
  refine ⟨by rw [he]; positivity [(sub_nonneg.mpr hz : 0 ≤ 1-z)],?_⟩
  rw [he,binaryCurvature]
  change q*(1-z)/((1-q)*(1-z*q)) ≤ (-ξ)*(q/(1-q)^2)
  have hnum : q*(1-z) ≤ q*(-ξ) := by
    refine mul_le_mul_of_nonneg_left ?_ hq₀.le
    linarith only [add_one_le_exp ξ]
  have hden : (1-q)^2 ≤ (1-q)*(1-z*q) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left h1 h0.le
  exact (div_le_div₀ (mul_nonneg hq₀.le (neg_nonneg.mpr hξ)) hnum (pow_pos h0 _) hden).trans_eq (by ring)

/-- The first spatial moment weighted by the Euler curvature. -/
def positiveSpatialCurvature {r : ℕ} (d : ℕ) (w : Fin (r+2) → ℝ) (ξ : ℝ)
    (k : Fin (r+2)) : ℝ :=
  ∑ i : PositiveAlphabet r d, (i.val.2.val k:ℝ)*binaryCurvature (ξ+positiveSpatialLog i w)

/-- Dropping a nonpositive count tilt changes the true positive-color
spatial loads by at most the tilt times the untilted curvature moments. -/
theorem positiveSpatialLoad_sub_tilt_le {r d : ℕ} (w : Fin (r+2) → ℝ) {ξ : ℝ}
    (hξ : ξ ≤ 0) (hw : ∀ i : PositiveAlphabet r d, positiveSpatialLog i w < 0)
    (k : Fin (r+2)) :
    0 ≤ positiveSpatialLoad d w 0 k-positiveSpatialLoad d w ξ k ∧
    positiveSpatialLoad d w 0 k-positiveSpatialLoad d w ξ k ≤
      (-ξ)*positiveSpatialCurvature d w 0 k := by
  rw [positiveSpatialLoad,positiveSpatialLoad,positiveSpatialCurvature,← sum_sub_distrib,mul_sum]
  simp only [zero_add,← mul_sub]
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _)
      (binaryDensity_sub_tilt_le (hw i) hξ).1
  · apply sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (binaryDensity_sub_tilt_le (hw i) hξ).2 (Nat.cast_nonneg _)

private theorem positiveCountMean_eq_sumDensity {r d : ℕ}
    (w : Fin (r+2) → ℝ) (ξ : ℝ) :
    positiveCountMean d (fun k => exp (w k)) ξ =
      ∑ i : PositiveAlphabet r d, binaryDensity (ξ+positiveSpatialLog i w) := by
  simp only [positiveCountMean,binaryDensity,exp_add,exp_positiveSpatialLog]

/-- The untilted positive-color count mean differs from the tilted
mean by at most the tilt times the true untilted count variance. -/
theorem positiveCountMean_sub_tilt_le {r d : ℕ} (w : Fin (r+2) → ℝ) {ξ : ℝ}
    (hξ : ξ ≤ 0) (hw : ∀ i : PositiveAlphabet r d, positiveSpatialLog i w < 0) :
    let u := fun k => exp (w k)
    0 ≤ positiveCountMean d u 0-positiveCountMean d u ξ ∧
    positiveCountMean d u 0-positiveCountMean d u ξ ≤ (-ξ)*positiveCountVariance d u 0 := by
  dsimp only
  rw [positiveCountMean_eq_sumDensity,positiveCountMean_eq_sumDensity,← sum_sub_distrib]
  simp only [positiveCountVariance,exp_zero,one_mul,mul_sum,zero_add]
  constructor
  · exact sum_nonneg fun i _ => (binaryDensity_sub_tilt_le (hw i) hξ).1
  · exact sum_le_sum fun i _ => by
      simpa only [binaryCurvature,exp_positiveSpatialLog] using (binaryDensity_sub_tilt_le (hw i) hξ).2

/-- The free spatial load of the one-coordinate denominator. -/
def axisDenominatorLoad (d : ℕ) (v : ℝ) : ℝ :=
  ∑ i ∈ range d, ((i:ℝ)+1)*binaryDensity (v*((i:ℝ)+1))

/-- The numerator gradient disappears on the spatial scale throughout
the interior count window, with a bound independent of the degree cap. -/
theorem axisDenominatorLoad_sub_le {v : ℝ} (hv : v < 0) (d n : ℕ) (s : ℝ)
    (hs : s < (n:ℝ)+1) (hsmall : exp (v*((n:ℝ)-s+1)) ≤ 1/2) :
    let D := axisDenominatorLoad d v-axisSpatialLoad d n v s
    0 ≤ D ∧ (-v)*D ≤ 4*exp ((v/2)*((n:ℝ)-s+1))/(1-exp (v/2)) := by
  dsimp only
  have he : axisDenominatorLoad d v-axisSpatialLoad d n v s =
      ∑ i ∈ range d, ((n:ℝ)+i-s+1)*binaryDensity (v*((n:ℝ)+i-s+1)) := by
    simp only [axisDenominatorLoad,axisSpatialLoad,sum_sub_distrib,sub_sub_cancel]
  rw [he,mul_sum]
  have H (i : ℕ) : 0 < (n:ℝ)+i-s+1 := by linarith only [hs,Nat.cast_nonneg (α:=ℝ) i]
  have hp (i : ℕ) : exp (v*((n:ℝ)+i-s+1)) ≤ 1/2 := by
    refine (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ?_ hv.le)).trans hsmall
    linarith only [Nat.cast_nonneg (α:=ℝ) i]
  have hd (i : ℕ) : 0 ≤ binaryDensity (v*((n:ℝ)+i-s+1)) :=
    div_nonneg (exp_pos _).le (by linarith only [hp i])
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (H i).le (hd i)),?_⟩
  let W := exp ((v/2)*((n:ℝ)-s+1))
  calc
    _ ≤ ∑ i ∈ range d, (4*W)*exp (v/2)^i := by
      apply sum_le_sum
      intro i _
      let q := (-v)*((n:ℝ)+i-s+1)
      have hq : 0 ≤ q := mul_nonneg (neg_nonneg.mpr hv.le) (H i).le
      have hexp : exp (v*((n:ℝ)+i-s+1)) = exp (-q) := by
        congr 1
        dsimp only [q]
        ring
      have hsmall' : exp (-q) ≤ 1/2 := (hexp ▸ hp i)
      have hb : binaryDensity (v*((n:ℝ)+i-s+1)) ≤ 2*exp (-q) := by
        unfold binaryDensity
        have hden : 0 < 1-exp (-q) := by linarith only [hsmall']
        rw [hexp,div_le_iff₀ hden]
        rw [mul_assoc,mul_left_comm 2 (exp (-q))]
        have hB : 1 ≤ 2*(1-exp (-q)) := by linarith only [hsmall']
        exact le_mul_of_one_le_right (exp_pos _).le hB
      have hqexp : q ≤ 2*exp (q/2) := by linarith only [add_one_le_exp (q/2)]
      rw [← mul_assoc]
      apply (mul_le_mul_of_nonneg_left hb hq).trans
      calc
        _ = (q*2)*exp (-q) := by ring
        _ ≤ (2*exp (q/2)*2)*exp (-q) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqexp (by positivity)) (exp_pos _).le
        _ = 4*exp (-(q/2)) := by
          rw [show 2*exp (q/2)*2 = 4*exp (q/2) by ring,mul_assoc,← exp_add]
          congr 2
          ring
        _ = _ := by
          dsimp only [W]
          rw [← exp_nat_mul,mul_assoc,← exp_add]
          congr 2
          dsimp only [q]
          ring
    _ ≤ _ := by
      have hv' : v/2 < 0 := div_neg_of_neg_of_pos hv (by norm_num)
      rw [← mul_sum,div_eq_mul_inv (4*exp ((v/2)*((n:ℝ)-s+1)))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← tsum_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr hv')]
      exact (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr hv')).sum_le_tsum _
        (fun _ _ => by positivity)

end
end Foulkes.FixedScale.Transition
