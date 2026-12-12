import Foulkes.FixedScale.Spatial.Sensitivity

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology
noncomputable section
variable {k d r : ℕ} {w f : Fin (r+2) → ℝ} {u t M : ℝ}

theorem curvature_pos {a : ℝ} (ha : a < 0) : 0 < binaryCurvature a :=
  div_pos (exp_pos _) (sq_pos_of_pos (sub_pos.mpr (exp_lt_one_iff.mpr ha)))

theorem density_change {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    (binaryDensity a - binaryDensity b)^2 / (binaryCurvature a + binaryCurvature b) ≤
      divergence a b := by
  rw [div_le_iff₀ (add_pos (curvature_pos ha) (curvature_pos hb))]
  unfold divergence
  have he := divergence_nonneg ha hb
  unfold divergence at he
  rcases le_total b a with h|h
  · have hd := Color.density_le h ha
    linarith only [mul_le_mul_of_nonneg_right (LargeBox.Saddle.density_support ha hb)
      (sub_nonneg.mpr hd),mul_nonneg he (curvature_pos hb).le]
  · have hd := Color.density_le h hb
    linarith only [mul_le_mul_of_nonneg_right (LargeBox.Saddle.density_support hb ha)
      (sub_nonneg.mpr hd),mul_nonneg he (curvature_pos ha).le]

namespace Saddle
variable (z : Saddle d w u) (y : Saddle d f t)

def variance := ∑ α ∈ parts (r+2) d 2, binaryCurvature (logAt α u z.v)

theorem variance_pos : 0 < z.variance := by
  have hd : 2 ≤ d := by have := z.fits;unfold Fits at this;omega
  exact sum_pos (fun _ hα => curvature_pos (logAt_neg z.count z.neg (nonsingleton _ _ _ hα)))
    ⟨axis d 0,axis_mem hd _⟩

theorem mean_change :
    (z.countMean-y.countMean)^2 / (z.variance + y.variance) ≤
      energy (parts (r+2) d 2) u z.v t y.v := by
  let S := parts (r+2) d 2
  let a (α) := logAt α u z.v (d:=d)
  let b (α) := logAt α t y.v (d:=d)
  have ha (α) (hα : α ∈ S) : a α < 0 := logAt_neg z.count z.neg (nonsingleton _ _ _ hα)
  have hb (α) (hα : α ∈ S) : b α < 0 := logAt_neg y.count y.neg (nonsingleton _ _ _ hα)
  have h₁ := sq_sum_div_le_sum_sq_div S (fun α => binaryDensity (a α)-binaryDensity (b α))
    (g:=fun α => binaryCurvature (a α)+binaryCurvature (b α)) (fun α hα =>
      add_pos (curvature_pos (ha _ hα)) (curvature_pos (hb _ hα)))
  rw [countMean,countMean,mean,mean,variance,variance,← sum_sub_distrib,← sum_add_distrib]
  exact h₁.trans (sum_le_sum fun α hα => density_change (ha _ hα) (hb _ hα))

def sensitivity (r : ℕ) (M : ℝ) :=
  exp (-M+2*(2*log (exp (-1))-2*((r:ℝ)+2)*(1+2)))/2^(r+4)

theorem sensitivity_pos (r : ℕ) (M : ℝ) : 0 < sensitivity r M :=
  div_pos (exp_pos _) (by positivity)

theorem support_lower (M : ℝ) (i : Fin (r+2)) :
    sensitivity r M * w i ≤ z.support M i*steps z.v i := by
  rw [sensitivity,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have he : z.box.floorMass M 2 (exp (-1)) =
      exp (-M+2*(2*log (exp (-1))-2*((r:ℝ)+2)*(1+2))) := by
    simp [Transition.Box.Rectangle.floorMass,Transition.Box.Rectangle.baseExponent,box,filled]
    ring
  rw [← he]
  exact (z.support_le M i).trans_eq (by ring)

end Saddle
end
end Foulkes.FixedScale.Spatial
