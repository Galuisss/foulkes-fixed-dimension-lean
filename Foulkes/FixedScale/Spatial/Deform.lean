import Foulkes.FixedScale.Spatial.Adaptive
import Foulkes.FixedScale.Spatial.Box
import Foulkes.FixedScale.Walls.LogShift

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology LargeBox Walls
noncomputable section

theorem absorb_distance {a D : ℝ} (ha : a < 0) (h : D ≤ -a) :
    D ≤ 4*exp (D/4)*(1-exp (a+D/4)) := by
  let b := -(a+D/4)
  have he : b*exp (a+D/4) ≤ 1-exp (a+D/4) := by
    have ht := mul_le_mul_of_nonneg_right (add_one_le_exp b) (exp_pos (a+D/4)).le
    simp only [b,← exp_add,neg_add_cancel,exp_zero] at ht
    unfold b; linarith only [ht]
  have hp := sub_pos.mpr (exp_lt_one_iff.mpr (show a+D/4 < 0 by linarith))
  have hl : D ≤ 2*b := by unfold b;linarith
  linarith only [mul_le_mul_of_nonneg_right hl (exp_pos (a+D/4)).le,he,hp,
    mul_le_mul_of_nonneg_right (add_one_le_exp (D/4)) hp.le]

theorem log_shift {a D δ : ℝ} {H : ℂ} (ha : a < 0) (hd : 0 ≤ D)
    (h : D ≤ -a) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/4) (hH : ‖H‖ ≤ δ*D) (θ : ℝ) :
    ‖AtomLog.linear (Complex.exp (a+H)) θ 1 - AtomLog.linear (exp a) θ 1‖ ≤
      8*δ*binaryCurvature (a+D/2)*θ^2 := by
  have hu : ‖H‖ ≤ D/4 := hH.trans (by linarith only [mul_le_mul_of_nonneg_right hδ' hd])
  let q := exp (a+D/4)
  let y := exp (a+D/2)
  have hy : y < 1 := exp_lt_one_iff.mpr (by linarith)
  have hq : q ≤ y := exp_le_exp.mpr (by linarith)
  have he : exp (a+‖H‖) ≤ q := exp_le_exp.mpr (by linarith)
  have h₁ : ‖H‖*exp (a+‖H‖) ≤ 4*δ*y*(1-q) := by
    have ht := mul_le_mul hH he (exp_pos _).le (mul_nonneg hδ hd)
    have hs := mul_le_mul_of_nonneg_left (absorb_distance ha h)
      (mul_nonneg hδ (show 0 ≤ q from (exp_pos _).le))
    have hh : y = q*exp (D/4) := by unfold y q;rw [← exp_add];congr 1;ring
    rw [hh]
    change δ*q*D ≤ δ*q*(4*exp (D/4)*(1-q)) at hs
    linarith only [ht,hs]
  refine (AtomLog.shift_bound θ (hq.trans_lt hy) he h₁).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have hn := sub_pos.mpr (hq.trans_lt hy)
  have hp := sub_pos.mpr hy
  have ht : 0 < y := exp_pos _
  change _ ≤ 8*δ*(y/(1-y)^2)
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (sub_le_sub_left hq 1) 2)
    (show 0 ≤ 8*δ*y*(1-q) by positivity)]

variable {k d : ℕ} {u δ : ℝ} {v : Fin k → ℝ} {p : Fin k → ℂ}

def slack (v : Fin k → ℝ) (i) := 1-exp (v i)
def inflate (v : Fin k → ℝ) (i) := v i+slack v i/2
def distance (v : Fin k → ℝ) (α : Atom k d) := ∑ i, (part α i:ℝ)*slack v i

theorem slack_pos (hv : ∀ i, v i < 0) (i) : 0 < slack v i :=
  sub_pos.mpr (exp_lt_one_iff.mpr (hv _))

theorem slack_le (v : Fin k → ℝ) (i) : slack v i ≤ -v i := by
  unfold slack; linarith only [add_one_le_exp (v i)]

theorem inflate_neg (hv : ∀ i, v i < 0) (i) : inflate v i < 0 := by
  unfold inflate;linarith only [slack_le v i,hv i]

theorem log_inflate (u : ℝ) (v : Fin k → ℝ) (α : Atom k d) :
    logAt α u (inflate v) = logAt α u v + distance v α/2 := by
  simp only [logAt,inflate,mul_add,sum_add_distrib,← mul_div_assoc,← sum_div,distance,add_assoc]

def increment (v : Fin k → ℝ) (p : Fin k → ℂ) (α : Atom k d) :=
  ∑ i, (part α i:ℂ)*(p i-v i)

theorem increment_bound (hp : p ∈ disk v (slack v) δ) (α : Atom k d) :
    ‖increment v p α‖ ≤ δ*distance v α := by
  rw [increment,distance,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul,Complex.norm_natCast,mul_left_comm δ]
  exact mul_le_mul_of_nonneg_left (hp i) (Nat.cast_nonneg _)

theorem distance_nonneg (hv : ∀ i, v i < 0) (α : Atom k d) :
    0 ≤ distance v α := sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (slack_pos hv i).le

theorem distance_le (hu : u ≤ 0) (v : Fin k → ℝ) (α : Atom k d) :
    distance v α ≤ -logAt α u v := by
  have ht := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (slack_le v i)
    (Nat.cast_nonneg (α:=ℝ) (part α i))
  simp only [mul_neg,sum_neg_distrib] at ht
  unfold distance logAt
  linarith only [hu,ht]

end
end Foulkes.FixedScale.Spatial
