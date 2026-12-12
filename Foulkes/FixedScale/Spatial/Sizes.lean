import Foulkes.FixedScale.Spatial.Marginal
import Foulkes.FixedScale.Spatial.Comparable
import Foulkes.FixedScale.LargeBox.Scale

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Transition
noncomputable section

theorem coordinate_third {k d : ℕ} {v : Fin k → ℝ} {u : ℝ} {S : Finset (Atom k d)}
    (hs : NonemptyParts S) (hu : u ≤ 0) (hv : ∀ i, v i < 0) (i : Fin k) :
    ∑ α ∈ S, Box.binaryThird (logAt α u v) * coordinate v α i ^ 3 ≤
      32*(momentCost k ^ 2 * amount v i) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (coordinate_sum (S:=S) hu hv i) (by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro α hα
  have ha := logAt_neg hu hv (hs _ hα)
  have he := (third_absorb ha (distance_nonneg hv α) (distance_le hu v α)).trans
    (mul_le_mul_of_nonneg_left (Color.density_le (twice_inflate u v α)
      (logAt_neg hu (inflate_neg (inflate_neg hv)) (hs _ hα))) (by norm_num))
  have hn := coordinate_pos hv α i
  have hp : 0 ≤ Box.binaryThird (logAt α u v) := by
    have := sub_pos.mpr (exp_lt_one_iff.mpr ha)
    unfold Box.binaryThird;positivity
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn (coordinate_le hv α i) 2) hp
  linarith only [mul_le_mul_of_nonneg_left (ht.trans he) hn]

namespace Saddle
open LargeBox (Phases spatialPhase)
variable {r d : ℕ} {w : Fin (r+2) → ℝ} {u M : ℝ} (z : Saddle d w u)

def mass (i : Fin (r+2)) := w i / width z.v i

theorem width_pos (i) : 0 < width z.v i := zero_lt_one.trans_le (width_ge z.neg i)
theorem mass_pos (i) : 0 < z.mass i := div_pos (z.weight_pos i) (z.width_pos i)
theorem mass_le (i) : z.mass i ≤ 2*amount z.v i := by
  rw [mass,div_le_iff₀ (z.width_pos i),amount]
  have ht := z.upper i
  rw [← width_div z.neg i] at ht
  linarith only [ht]

theorem amount_le (hw : 2^(r+3) < w 0) (hm : -M ≤ u) (i) :
    amount z.v i ≤ lowerConstant r M*z.mass i := by
  rw [mass,← mul_div_assoc,le_div_iff₀ (z.width_pos i),amount]
  have ht := z.lower hw hm i
  rw [← width_div z.neg i] at ht
  linarith only [ht]

def lengths (i : Fin (r+2)) := width z.v i * √(z.mass i)

theorem lengths_pos (i) : 0 < z.lengths i := mul_pos (z.width_pos i) (sqrt_pos.mpr (z.mass_pos i))

/-- A spatial coefficient uses a free Gaussian count coordinate. -/
def countSize (joint : Bool) := if joint then √z.variance else 1

def sizes (joint : Bool) : Phases r := Fin.cons (z.countSize joint) z.lengths

def scale (joint : Bool) := (Matrix.diagonal (fun i => (z.sizes joint i)⁻¹)).toLin'

def countPhase (joint : Bool) (v : Phases r) : ℝ := if joint then v 0 else 0

def angle (v : Phases r) (i : Fin (r+2)) := v i.succ

theorem sizes_pos (joint : Bool) (i : Fin (r+3)) : 0 < z.sizes joint i := by
  cases i using Fin.cases with
  | zero =>
    rw [sizes,Fin.cons_zero,countSize]
    split_ifs;exact sqrt_pos.mpr z.variance_pos
    exact zero_lt_one
  | succ i => exact z.lengths_pos i

theorem scale_det (joint : Bool) : (z.scale joint).det = (∏ i,z.sizes joint i)⁻¹ := by
  rw [scale,LinearMap.det_toLin',Matrix.det_diagonal,prod_inv_distrib]

theorem scale_pos (joint : Bool) : 0 < (z.scale joint).det := by
  rw [z.scale_det]
  exact inv_pos.mpr (prod_pos fun i _ => z.sizes_pos _ _)

theorem scale_eval (joint : Bool) (v : Phases r) (i : Fin (r+3)) :
    z.scale joint v i = v i/z.sizes joint i := by
  rw [scale,Matrix.toLin'_apply,Matrix.mulVec_diagonal,div_eq_inv_mul]

theorem angle_eval (joint : Bool) (v : Phases r) (i : Fin (r+2)) :
    width z.v i*angle (z.scale joint v) i = v i.succ/√(z.mass i) := by
  rw [angle,scale_eval,sizes,Fin.cons_succ,lengths]
  have := z.width_pos i
  field_simp

theorem scaled_count (joint : Bool) (v : Phases r) :
    z.variance*(countPhase joint (z.scale joint v))^2 ≤ (v 0)^2 := by
  cases joint
  · simpa [countPhase] using sq_nonneg (v 0)
  simp only [countPhase,ite_true,scale_eval,sizes,Fin.cons_zero,countSize,div_pow,
    sq_sqrt z.variance_pos.le,mul_div_cancel₀ _ z.variance_pos.ne',le_refl]

end Saddle
end
end Foulkes.FixedScale.Spatial
