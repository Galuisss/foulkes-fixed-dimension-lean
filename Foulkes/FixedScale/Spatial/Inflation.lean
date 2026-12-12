import Foulkes.FixedScale.Spatial.Center
import Foulkes.FixedScale.Spatial.Rounding

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology
noncomputable section
variable {k d : ℕ} {v : Fin k → ℝ} {u : ℝ}

theorem slack_half {a D : ℝ} (hD : D ≤ -a) :
    1-exp a ≤ 2*(1-exp (a+D/2)) := by
  have he := exp_le_exp.mpr (show a+D/2 ≤ a/2 by linarith only [hD])
  have hf : exp (a/2)^2 = exp a := by rw [sq,← exp_add,add_halves]
  linarith only [he,hf,sq_nonneg (1-exp (a/2))]

theorem width_inflate (hv : ∀ i, v i < 0) (i) :
    width (inflate v) i ≤ 2*width v i := by
  have h₁ := sub_pos.mpr (exp_lt_one_iff.mpr (hv i))
  have h₂ := sub_pos.mpr (exp_lt_one_iff.mpr (inflate_neg hv i))
  unfold width
  field_simp
  rw [mul_comm _ (2:ℝ)];exact slack_half (slack_le v i)

theorem volume_inflate (hv : ∀ i, v i < 0) : volume (inflate v) ≤ 2^k*volume v := by
  have ht := prod_le_prod₀ (s:=univ) (fun i _ => zero_le_one.trans (width_ge (inflate_neg hv) i))
    (fun i _ => width_inflate hv i)
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,volume] using ht

theorem curvature_compare {a b : ℝ} (ha : a < 0) (hb : b ≤ a/2) :
    binaryCurvature b ≤ 8*binaryCurvature a + 16*exp b := by
  have h₁ := sub_pos.mpr (exp_lt_one_iff.mpr ha)
  have h₂ := sub_pos.mpr (exp_lt_one_iff.mpr (hb.trans_lt (by linarith)))
  have he : 1-exp a ≤ 2*(1-exp b) := by
    have hh := slack_half (show 2*(b-a) ≤ -a by linarith)
    rwa [show a+2*(b-a)/2 = b by ring] at hh
  unfold binaryCurvature
  rcases le_total (exp b) (1/2) with ht|ht
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [div_le_iff₀ (sq_pos_of_pos h₂)]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (by linarith : 1/2 ≤ 1-exp b) 2
    linarith only [mul_le_mul_of_nonneg_left hh (exp_pos b).le,exp_pos b]
  · have hu : exp b ≤ 2*exp a ∨ 1/4 ≤ 1-exp b := by
      by_cases h : 1/2 ≤ exp a
      · exact Or.inl (by linarith)
      exact Or.inr (by linarith)
    rcases hu with hu|hu
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul hu (pow_le_pow_left₀ h₁.le he 2)
        (sq_nonneg _) (by positivity)]
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [div_le_iff₀ (sq_pos_of_pos h₂)]
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4) hu 2
      linarith only [mul_le_mul_of_nonneg_left hh (exp_pos b).le]

theorem exp_sum_le (S : Finset (Atom k d)) (hu : u ≤ 0) (hv : ∀ i, v i < 0) :
    ∑ α ∈ S, exp (logAt α u v) ≤ volume v := by
  let f := fun i (m : ℕ) => exp (v i)^m
  have ht (α : Atom k d) : exp (logAt α u v) ≤ ∏ i, f i (part α i) := by
    rw [logAt,exp_add,exp_sum]
    simp_rw [exp_nat_mul]
    exact mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr hu)
  have hf (i) (m) : 0 ≤ f i m := by unfold f; positivity
  refine (sum_le_sum (fun α _ => ht α)).trans ((box_sum S f hf).trans ?_)
  apply prod_le_prod₀ (fun i _ => sum_nonneg fun m _ => hf i m)
  intro i _
  simpa only [f,Nat.zero_add,pow_one,width] using
    geom_zero (exp_pos _).le (exp_lt_one_iff.mpr (hv i)) 0 d

theorem variance_upper {S : Finset (Atom k d)} (hs : NonemptyParts S)
    (hu : u ≤ 0) (hv : ∀ i, v i < 0) {z : Fin k → ℝ} (hz : ∀ i, z i ≤ inflate v i) :
    ∑ α ∈ S, binaryCurvature (logAt α u z) ≤
      8*(∑ α ∈ S,binaryCurvature (logAt α u v)) + 16*(2^k*volume v) := by
  have he (α : Atom k d) : logAt α u z ≤ logAt α u (inflate v) := by
    exact add_le_add le_rfl (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz i) (Nat.cast_nonneg _))
  have ht := sum_le_sum (s:=S) fun α hα => curvature_compare (logAt_neg hu hv (hs α hα))
    ((he α).trans (by rw [log_inflate];linarith only [distance_le hu v α]))
  rw [sum_add_distrib,← mul_sum,← mul_sum] at ht
  refine ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  exact (sum_le_sum (fun α _ => exp_le_exp.mpr (he α))).trans
    ((exp_sum_le S hu (inflate_neg hv)).trans (volume_inflate hv))

end
end Foulkes.FixedScale.Spatial
