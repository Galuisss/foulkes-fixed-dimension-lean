import Foulkes.FixedScale.Poisson.Jump
import Foulkes.FixedScale.LargeBox.Rows

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Real Filter Topology
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A : ℝ}

theorem spatial_weighted (v : Phases r) (i : Fin (r+3)) :
    |spatialPhase (z.scale v) i| * weight x i ≤ |v i| * √(n:ℝ) := by
  cases i using Fin.cases with
  | zero =>
    simp only [spatialPhase,Fin.cons_zero,abs_zero,zero_mul]; positivity
  | succ i =>
    have hl : z.massScale i.succ ≤ n := by
      exact mul_le_of_le_one_right z.n_pos.le (z.odds_le_one i)
    have hh := sqrt_pos.mpr (z.massScale_pos i.succ)
    have ht : z.span i*|spatialPhase (z.scale v) i.succ| = |v i.succ|/√(z.massScale i.succ) := by
      rw [← abs_of_pos (z.span_pos i),← abs_mul,z.span_scale,abs_div,abs_of_pos hh]
    rw [← z.mass_time_length i,mul_comm _ (z.length _),← mul_assoc,mul_comm _ (z.length _)]
    change z.span i*|spatialPhase (z.scale v) i.succ| * _ ≤ _
    rw [ht,show |v i.succ|/√(z.massScale i.succ)*z.massScale i.succ =
      |v i.succ| * √(z.massScale i.succ) by
        rw [div_mul_eq_mul_div,div_eq_iff hh.ne',mul_assoc,← sq,sq_sqrt (z.massScale_pos i.succ).le] ]
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hl) (abs_nonneg _)

theorem phase_bound (v : Phases r) (B : Finset (Fin (r+3))) :
    z.meanPhase (z.scale v 0) (blank B (spatialPhase (z.scale v))) ≤
      (|v 0| + ∑ i,|v i|)*√(n:ℝ) := by
  rw [meanPhase,add_mul,sum_mul]
  refine add_le_add ?_ (sum_le_sum fun i _ => ?_)
  · rw [scale_eval,sizes,Fin.cons_zero,abs_div,abs_of_pos (sqrt_pos.mpr z.n_pos),
      div_mul_eq_mul_div,div_le_iff₀ (sqrt_pos.mpr z.n_pos),mul_assoc,← sq,sq_sqrt z.n_pos.le]
  · by_cases hi : i ∈ B
    · simp only [blank,hi,ite_true,abs_zero,zero_mul]; positivity
    · simpa only [blank,hi,ite_false] using z.spatial_weighted v i

theorem radius_times_n (h : z.Regular A) (i : Fin (r+2)) :
    exp (z.v i.succ)*n ≤ 2*A*weight x i.succ := by
  have hA := zero_lt_one.trans_le h.one
  have he := z.space_upper h.one h.count i
  have ht : z.odds i * n ≤ weight x i.succ := by
    rw [odds,div_mul_eq_mul_div,div_le_iff₀ (add_pos (weight_pos _ _) z.n_pos)]
    linarith only [sq_nonneg (weight x i.succ)]
  exact (mul_le_mul_of_nonneg_right he z.n_pos.le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht (by positivity))

theorem budget_bound (h : z.Regular A) (v : Phases r) (B : Finset (Fin (r+3))) (i : Fin (r+2)) :
    z.poissonBudget i (z.scale v 0) (blank B (spatialPhase (z.scale v))) ≤
      2*A*weight x i.succ*((4*(2*A*weight x i.succ)+6*weight x i.succ)/n +
        4*(|v 0| + ∑ j,|v j|)/√(n:ℝ)) := by
  have ha := zero_lt_one.trans_le h.one
  have hn := z.n_pos
  have ht := z.radius_times_n h i
  have hw := weight_pos x i.succ
  let U := |v 0|+∑ j, |v j|
  have hu : 0 ≤ U := by unfold U; positivity
  let K := 4*(2*A*weight x i.succ)+6*weight x i.succ
  have hk : 0 ≤ K := by unfold K;positivity
  have h₁ := z.phase_bound v B
  have h₂ : 4*exp (z.v i.succ)*n + 4*z.meanPhase (z.scale v 0) (blank B (spatialPhase (z.scale v))) +
      6*weight x i.succ ≤ K + 4*U*√(n:ℝ) := by
    unfold K U; linarith only [ht,h₁]
  refine (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le).trans ?_
  have hh : K + 4*U*√(n:ℝ) = n*(K/n+4*U/√(n:ℝ)) := by
    rw [mul_add (n:ℝ),mul_div_cancel₀ _ hn.ne',← mul_div_assoc (n:ℝ),add_right_inj,eq_div_iff (sqrt_pos.mpr hn).ne',
      mul_assoc (4*U),← sq,sq_sqrt hn.le,mul_comm (n:ℝ)]
  rw [hh,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht (by positivity)

end
end Foulkes.FixedScale.LargeBox.Saddle
