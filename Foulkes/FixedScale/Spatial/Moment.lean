import Foulkes.FixedScale.Spatial.Inflation

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Transition
noncomputable section
variable {k d : ℕ} {v : Fin k → ℝ} {u : ℝ}

theorem slack_inflate (v : Fin k → ℝ) (i) : slack v i ≤ 2*slack (inflate v) i :=
  slack_half (slack_le v i)

theorem inflate_bound (v : Fin k → ℝ) (i) : exp (inflate v i) ≤ exp 1*exp (v i) := by
  rw [inflate,← exp_add,exp_le_exp,slack]
  linarith only [exp_pos (v i)]

theorem absorb_half {a D : ℝ} (ha : a < 0) (h : D ≤ -a) :
    D ≤ 4*exp (D/4)*(1-exp (a+D/2)) := by
  let b := -(a+D/2)
  have he : b*exp (a+D/2) ≤ 1-exp (a+D/2) := by
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp b) (exp_pos (a+D/2)).le
    simp only [b,← exp_add,neg_add_cancel,exp_zero] at ht
    unfold b;linarith only [ht]
  have hp := sub_pos.mpr (exp_lt_one_iff.mpr (show a+D/2 < 0 by linarith))
  have hl : D ≤ 2*b := by unfold b;linarith
  linarith only [mul_le_mul_of_nonneg_right hl (exp_pos (a+D/2)).le,he,hp,
    mul_le_mul_of_nonneg_right (add_one_le_exp (D/4)) hp.le]

theorem curvature_absorb {a D : ℝ} (ha : a < 0) (hd : 0 ≤ D) (h : D ≤ -a) :
    D*binaryCurvature (a+D/2) ≤ 4*binaryDensity (a+3*D/4) := by
  have hp := sub_pos.mpr (exp_lt_one_iff.mpr (show a+D/2 < 0 by linarith))
  have hq := sub_pos.mpr (exp_lt_one_iff.mpr (show a+3*D/4 < 0 by linarith))
  have he := absorb_half ha h
  have hu : exp (a+3*D/4) = exp (a+D/2)*exp (D/4) := by rw [← exp_add];congr 1;ring
  have hm : 1-exp (a+3*D/4) ≤ 1-exp (a+D/2) := sub_le_sub_left (exp_le_exp.mpr (by linarith)) _
  rw [binaryCurvature,binaryDensity,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) hq]
  have hh := mul_le_mul he hm hq.le (by positivity)
  rw [hu] at hh ⊢
  linarith only [mul_le_mul_of_nonneg_left hh (exp_pos (a+D/2)).le]

theorem third_absorb {a D : ℝ} (ha : a < 0) (hd : 0 ≤ D) (h : D ≤ -a) :
    D^2*Box.binaryThird a ≤ 32*binaryDensity (a+3*D/4) := by
  have he : D*Box.binaryThird a ≤ 8*binaryCurvature (a+D/2) := by
    have hp := sub_pos.mpr (exp_lt_one_iff.mpr ha)
    have hq := sub_pos.mpr (exp_lt_one_iff.mpr (show a+D/2 < 0 by linarith))
    have h₁ := (absorb_distance ha h).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith : D/4 ≤ D/2)) (by norm_num))
      (sub_le_sub_left (exp_le_exp.mpr (by linarith : a ≤ a+D/4)) 1)
      (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))) (by positivity))
    have h₂ := pow_le_pow_left₀ hq.le (sub_le_sub_left
      (exp_le_exp.mpr (by linarith : a ≤ a+D/2)) 1) 2
    rw [Box.binaryThird,binaryCurvature,← mul_div_assoc,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity),exp_add a (D/2)]
    have ht := mul_le_mul (mul_le_mul h₁ (show 1+exp a ≤ 2 by linarith)
      (by positivity) (by positivity)) h₂ (by positivity) (by positivity)
    rw [exp_add a (D/2)] at ht
    linarith only [mul_le_mul_of_nonneg_left ht (exp_pos a).le]
  linarith only [mul_le_mul_of_nonneg_left he hd,curvature_absorb ha hd h]

def coordinate (v : Fin k → ℝ) (α : Atom k d) (i : Fin k) := (part α i:ℝ)*slack v i

theorem coordinate_pos (hv : ∀ i, v i < 0) (α : Atom k d) (i) :
    0 ≤ coordinate v α i := mul_nonneg (Nat.cast_nonneg _) (slack_pos hv i).le

theorem coordinate_le (hv : ∀ i, v i < 0) (α : Atom k d) (i) :
    coordinate v α i ≤ distance v α :=
  single_le_sum (f:=coordinate v α) (fun j _ => coordinate_pos hv _ j) (mem_univ i)

theorem twice_inflate (u : ℝ) (v : Fin k → ℝ) (α : Atom k d) :
    logAt α u v + 3*distance v α/4 ≤ logAt α u (inflate (inflate v)) := by
  have hh := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (slack_inflate v i)
    (Nat.cast_nonneg (α:=ℝ) (part α i))
  simp only [mul_left_comm _ (2:ℝ),← mul_sum] at hh
  rw [log_inflate,log_inflate]
  unfold distance;linarith only [hh]

end
end Foulkes.FixedScale.Spatial
