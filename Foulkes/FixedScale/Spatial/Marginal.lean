import Foulkes.FixedScale.Spatial.Moment

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Transition
noncomputable section
variable {k d : ℕ} {v : Fin k → ℝ} {u : ℝ}

def amount (v : Fin k → ℝ) (i : Fin k) := exp (v i)*volume v

def momentCost (k : ℕ) := 2*exp 1*2*2^k

theorem amount_pos (hv : ∀ i, v i < 0) (i) : 0 < amount v i :=
  mul_pos (exp_pos _) (zero_lt_one.trans_le (volume_ge hv))

theorem momentCost_pos (k : ℕ) : 0 < momentCost k := by unfold momentCost;positivity

theorem load_inflate (S : Finset (Atom k d)) (hu : u ≤ 0) (hv : ∀ i, v i < 0) (i : Fin k) :
    load S u (inflate v) i ≤ momentCost k * (exp (v i) * width v i * volume v) := by
  have he := inflate_neg hv
  have hp := zero_le_one.trans (width_ge he i)
  have hq := zero_le_one.trans (volume_ge he)
  have ht := zero_le_one.trans (width_ge hv i)
  refine (load_upper S hu he i).trans ?_
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (inflate_bound v i) (by norm_num : (0:ℝ) ≤ 2))
    (width_inflate hv i) hp (by positivity)) (volume_inflate hv) hq (by positivity)).trans_eq ?_
  unfold momentCost;ring

theorem coordinate_sum {S : Finset (Atom k d)} (hu : u ≤ 0) (hv : ∀ i, v i < 0) (i : Fin k) :
    ∑ α ∈ S, coordinate v α i * binaryDensity (logAt α u (inflate (inflate v))) ≤
      momentCost k ^ 2 * amount v i := by
  have he := load_inflate S hu (inflate_neg hv) i
  have hi := zero_le_one.trans (width_ge (inflate_neg hv) i)
  have ht := zero_le_one.trans (width_ge hv i)
  have hu' := mul_le_mul (mul_le_mul (inflate_bound v i) (width_inflate hv i)
    hi (by positivity)) (volume_inflate hv) (zero_le_one.trans (volume_ge (inflate_neg hv)))
    (by positivity)
  have hc := momentCost_pos k
  have h₁ : load S u (inflate (inflate v)) i ≤
      momentCost k ^ 2 * amount v i * width v i := by
    have h₂ := mul_le_mul_of_nonneg_left hu' hc.le
    have h₃ : 0 < volume v := zero_lt_one.trans_le (volume_ge hv)
    unfold amount momentCost at *
    linarith only [he,h₂,mul_pos (show 0 < 2*exp 1*2*(2:ℝ)^k by positivity)
      (show 0 < exp 1 * exp (v i) * (2*width v i) * (2^k * volume v) by
        have := width_ge hv i; have := zero_lt_one.trans_le this; positivity)]
  have hs := mul_le_mul_of_nonneg_left h₁ (slack_pos hv i).le
  rw [load,mul_sum] at hs
  refine le_trans ?_ (hs.trans_eq ?_)
  · exact le_of_eq (sum_congr rfl fun α _ => by unfold coordinate;ring)
  · rw [mul_left_comm,show slack v i * width v i = 1 from mul_inv_cancel₀ (slack_pos hv _).ne',mul_one]

theorem coordinate_covariance {S : Finset (Atom k d)} (hs : NonemptyParts S)
    (hu : u ≤ 0) (hv : ∀ i, v i < 0) (i : Fin k) {z : Fin k → ℝ} (hz : ∀ i, z i ≤ inflate v i) :
    ∑ α ∈ S, binaryCurvature (logAt α u z) * coordinate v α i ^ 2 ≤
      4*(momentCost k ^ 2 * amount v i) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (coordinate_sum (S:=S) hu hv i) (by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro α hα
  let a := logAt α u v
  let b := logAt α u z
  let D := distance v α
  have hl : b ≤ a+D/2 := (show b ≤ logAt α u (inflate v) from add_le_add le_rfl
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hz j) (Nat.cast_nonneg _))).trans_eq
    (log_inflate u v α)
  have ha : a < 0 := logAt_neg hu hv (hs _ hα)
  have hd : D ≤ -a := distance_le hu v α
  have hp : 0 < 1-exp (a+D/2) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hc : binaryCurvature b ≤ binaryCurvature (a+D/2) :=
    div_le_div₀ (exp_pos _).le (exp_le_exp.mpr hl) (sq_pos_of_pos hp)
      (pow_le_pow_left₀ hp.le (sub_le_sub_left (exp_le_exp.mpr hl) 1) 2)
  have he := (curvature_absorb ha (distance_nonneg hv α) hd).trans
    (mul_le_mul_of_nonneg_left (Color.density_le (twice_inflate u v α)
      (logAt_neg hu (inflate_neg (inflate_neg hv)) (hs _ hα))) (by norm_num))
  have hn := coordinate_pos hv α i
  have ht := mul_le_mul (coordinate_le hv α i) hc
    (div_nonneg (exp_pos _).le (sq_nonneg _)) (distance_nonneg hv α)
  change binaryCurvature b * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left (ht.trans he) hn]

end
end Foulkes.FixedScale.Spatial
