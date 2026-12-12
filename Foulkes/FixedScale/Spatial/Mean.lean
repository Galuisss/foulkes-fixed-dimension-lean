import Foulkes.FixedScale.Spatial.Scale
import Foulkes.FixedScale.Spatial.Compact
import Foulkes.FixedScale.Spatial.BoxTransfer
import Foulkes.Transition.Box.Moments

namespace Foulkes.FixedScale.Spatial.Saddle
open Finset Real Filter Topology
noncomputable section
variable {r d : ℕ} {w : Fin (r+2) → ℝ} {u M R : ℝ} (z : Saddle d w u)

theorem upper_radii : z.box.UpperRadii u (pad z.v) z.sparsity (1/2) 1 := by
  refine ⟨rfl,z.count,by norm_num,zero_le_one,fun i => (z.sparsity_pos i).le,fun i => ?_,fun i => ?_⟩
  · change z.v i ≤ -((1/2)/(steps z.v i:ℝ))
    have hs : (0:ℝ) < steps z.v i := by exact_mod_cast steps_pos z.neg i
    rw [le_neg,div_le_iff₀ hs]
    linarith only [width_lower z.neg i,mul_le_mul_of_nonneg_left (le_steps z.neg i)
      (neg_nonneg.mpr (z.neg i).le)]
  · rw [one_mul]
    exact z.radius_le i

def countMean := mean (parts (r+2) d 2) u z.v

def floorConstant (r : ℕ) (M : ℝ) := exp (-M-3-((r:ℝ)+3))/(2^(r+2)*2^(r+2))

theorem count_lower (hw : 2^(r+3) < w 0) (hm : -M ≤ u) (hs : Scale w R) :
    floorConstant r M * R ≤ z.countMean := by
  let T := fun a : z.box.Grid => z.box.shifted 0 (steps z.v 0) le_rfl a
  have hinj : Function.Injective T := z.box.shifted_injective 0 le_rfl
  let f := fun α : Atom (r+2) d => binaryDensity (logAt α u z.v)
  have ht (a) : T a ∈ parts (r+2) d 2 := (covers z.neg z.fits).2.2 _ _ _ _
  have hl (α) (hα : α ∈ parts (r+2) d 2) :=
    density_ge (logAt_neg z.count z.neg (nonsingleton _ _ α hα))
  have hsum : ∑ a, f (T a) ≤ z.countMean := by
    rw [← sum_image hinj.injOn]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun a _ => ht a)
      (fun α hα _ => (exp_pos _).le.trans (hl α hα))
  have he (a) : exp (-M-3-((r:ℝ)+3)) ≤ f (T a) := by
    refine le_trans (exp_le_exp.mpr ?_) (hl _ (ht a))
    exact le_trans (by linarith only [hm,z.large_head hw]) (filled_lower z.neg z.fits u 0 a)
  have h₁ := (sum_le_sum (s:=univ) (fun a _ => he a)).trans hsum
  rw [sum_const,card_univ,nsmul_eq_mul] at h₁
  have hcard : R ≤ 2^(r+2)*2^(r+2) * (Fintype.card z.box.Grid:ℝ) := by
    rw [mul_assoc]
    exact (z.scale_le hs).trans (mul_le_mul_of_nonneg_left (filled_size z.neg z.fits) (by positivity))
  refine le_trans ?_ h₁
  rw [floorConstant,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hcard (exp_pos (-M-3-((r:ℝ)+3))).le]

theorem count_upper :
    z.countMean ≤ exp u * (((r:ℝ)+2)*width z.v 0 * log (2*width z.v 0) +
      2^(r+2)*volume z.v*2) := by
  refine (mean_upper (nonsingleton _ _) z.count z.neg).trans (mul_le_mul_of_nonneg_left
    (add_le_add ?_ le_rfl) (exp_pos _).le)
  have ht (i) : width z.v i * log (2*width z.v i) ≤ width z.v 0 * log (2*width z.v 0) := by
    have hw := width_anti z.neg (z.strict.antitone (Fin.zero_le i))
    have hp := width_ge z.neg i
    exact mul_le_mul hw (log_le_log (by linarith) (by linarith only [hw]))
      (log_nonneg (by linarith)) (zero_le_one.trans (width_ge z.neg _))
  have h := sum_le_sum (s:=univ) fun i _ => ht i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat,← mul_assoc] at h
  exact h

theorem count_upper_log (hw : 2^(r+3) < w 0) (hm : -M ≤ u) (hs : Scale w R) :
    z.countMean ≤ (r+2:ℝ)*(1+lowerConstant r M*2^(r+2)*w 0/R) * log (2*((d:ℝ)+1)) +
      2^(r+2)*volumeConstant r M*R*2 := by
  have hu := z.width_le 0
  have hl := width_ge z.neg 0
  have ht : width z.v 0 ≤ 1+lowerConstant r M*2^(r+2)*w 0/R := by
    rw [add_comm (1:ℝ),← sub_le_iff_le_add,le_div_iff₀ hs.pos]
    linarith only [mul_le_mul_of_nonneg_left (z.scale_le hs) (sub_nonneg.mpr hl),
      mul_le_mul_of_nonneg_left (z.lower hw hm 0) (by positivity : 0 ≤ (2:ℝ)^(r+2))]
  refine z.count_upper.trans ((mul_le_of_le_one_left ?_ (exp_le_one_iff.mpr z.count)).trans ?_)
  · have := z.volume_pos
    have hlog := log_nonneg (by linarith : 1 ≤ 2*width z.v 0)
    have := zero_lt_one.trans_le hl
    positivity
  refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity))
    (log_le_log (by linarith) (by linarith only [hu])) (log_nonneg (by linarith))
    (mul_nonneg (by positivity) (zero_le_one.trans (hl.trans ht)))) ?_
  rw [mul_assoc (2^(r+2):ℝ) (volumeConstant r M)]
  gcongr
  exact z.volume_le hs hw hm

end
end Foulkes.FixedScale.Spatial.Saddle
