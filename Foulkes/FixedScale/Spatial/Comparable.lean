import Foulkes.FixedScale.Spatial.Inflation

namespace Foulkes.FixedScale.Spatial.Saddle
open Finset Real Filter Topology Transition
noncomputable section
variable {r d : ℕ} {w f : Fin (r+2) → ℝ} {u M : ℝ} (z : Saddle d w u) (y : Saddle d f u)

theorem mean_le_variance : z.countMean ≤ z.variance := by
  apply sum_le_sum
  intro α hα
  have hn := sub_pos.mpr (exp_lt_one_iff.mpr (logAt_neg z.count z.neg (nonsingleton _ _ α hα)))
  rw [binaryDensity,binaryCurvature]
  exact div_le_div_of_nonneg_left (exp_pos _).le (sq_pos_of_pos hn)
    (by rw [sq];exact mul_le_of_le_one_right hn.le (sub_le_self _ (exp_pos _).le))

include z in
theorem weight_pos (i) : 0 < w i := by
  have hd : 2 ≤ d := by have := z.fits;unfold Fits at this;omega
  have hp (α) (hα : α ∈ parts (r+2) d 2) := (exp_pos _).trans_le
    (density_ge (logAt_neg z.count z.neg (nonsingleton _ _ α hα)))
  rw [← z.eqs]
  refine sum_pos' (fun α hα => mul_nonneg (Nat.cast_nonneg _) (hp _ hα).le)
    ⟨axis d i,axis_mem hd i,mul_pos ?_ (hp _ (axis_mem hd i))⟩
  simpa only [axis_part,ite_true,Nat.cast_pos] using (show 0 < d by omega)

def varianceRatio (r : ℕ) (M : ℝ) :=
  8+16*2^(r+2)*(volumeConstant r M/floorConstant r M)

theorem floorConstant_pos (r : ℕ) (M : ℝ) : 0 < floorConstant r M := by
  unfold floorConstant;positivity

theorem volumeConstant_pos (r : ℕ) (M : ℝ) : 0 < volumeConstant r M := by
  have := lowerConstant_pos r M
  unfold volumeConstant;positivity

theorem varianceRatio_pos (r : ℕ) (M : ℝ) : 0 < varianceRatio r M := by
  have := floorConstant_pos r M
  have := volumeConstant_pos r M
  unfold varianceRatio;positivity

theorem volume_variance (hw : 2^(r+3) < w 0) (hm : -M ≤ u) :
    volume z.v ≤ volumeConstant r M/floorConstant r M*z.variance := by
  obtain ⟨R,hR⟩ := scale_exists (w:=w) fun i => (z.weight_pos i).le
  refine (z.volume_le hR hw hm).trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (floorConstant_pos r M)]
  linarith only [mul_le_mul_of_nonneg_left
    ((z.count_lower hw hm hR).trans z.mean_le_variance) (volumeConstant_pos r M).le]

theorem variance_inflate (hw : 2^(r+3) < w 0) (hm : -M ≤ u)
    {v : Fin (r+2) → ℝ} (hv : ∀ i, v i ≤ inflate z.v i) :
    ∑ α ∈ parts (r+2) d 2, binaryCurvature (logAt α u v) ≤ varianceRatio r M*z.variance := by
  refine (variance_upper (nonsingleton _ _) z.count z.neg hv).trans ?_
  change 8*z.variance + _ ≤ _
  rw [varianceRatio,add_mul]
  refine add_le_add le_rfl ?_
  linarith only [mul_le_mul_of_nonneg_left (z.volume_variance hw hm) (show 0 ≤ (2:ℝ)^(r+2) by positivity)]


theorem support_uniform (hm : ∀ i, 1 ≤ w i) (M : ℝ) (i : Fin (r+2)) :
    sensitivity r M ≤ z.support M i := by
  by_cases hi : 1 < steps z.v i
  · have hh : sensitivity r M ≤ z.box.floorMass M 2 (exp (-1)) := by
      have he : z.box.floorMass M 2 (exp (-1)) =
          exp (-M+2*(2*log (exp (-1))-2*((r:ℝ)+2)*(1+2))) := by
        simp [Transition.Box.Rectangle.floorMass,Transition.Box.Rectangle.baseExponent,box,filled]
        ring
      rw [he,sensitivity]
      exact div_le_self (exp_pos _).le (one_le_pow₀ (by norm_num))
    rw [support,sparsity,ite_eq_left hi,mul_one]
    exact hh.trans (le_mul_of_one_le_right (z.box.floorMass_pos _ _ _).le
      (by exact_mod_cast z.box.card_grid_pos))
  have hs : steps z.v i = 1 := le_antisymm (le_of_not_gt hi) (steps_pos z.neg i)
  have ht := z.support_lower M i
  rw [hs,Nat.cast_one,mul_one] at ht
  exact (le_mul_of_one_le_right (sensitivity_pos _ _).le (hm i)).trans ht

end
end Foulkes.FixedScale.Spatial.Saddle
