import Foulkes.FixedScale.LargeBox.GapIdentity

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology
noncomputable section

theorem geometric_mirror {y : ℝ} (hy : 0 ≤ y) (h : ℕ) :
    ((h:ℝ)+1)*√(y^h) ≤ ∑ i ∈ range (h+1), y^i := by
  have ht (i : ℕ) (hi : i ∈ range (h+1)) :
      2*√(y^h) ≤ y^i + y^(h+1-1-i) := by
    have hi' := mem_range.mp hi
    have he : y^h = y^i*y^(h-i) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
    rw [Nat.add_sub_cancel,he,sqrt_mul (by positivity)]
    linarith only [sq_nonneg (√(y^i)-√(y^(h-i))),sq_sqrt (pow_nonneg hy i),
      sq_sqrt (pow_nonneg hy (h-i))]
  have hu := sum_le_sum ht
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,sum_add_distrib,
    sum_range_reflect] at hu
  linarith only [hu]

/-- A uniform summable bound for the geometric first moment in the
h-th summand of the logarithmic expansion. -/
theorem geom_first {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) (h : ℕ) :
    y^(h+1) / (1-y^(h+1))^2 ≤ y/(1-y)^2 / ((h:ℝ)+1)^2 := by
  have hp := sub_pos.mpr hy'
  have hq := sub_pos.mpr (pow_lt_one₀ hy hy' (Nat.succ_ne_zero h))
  have hl := mul_le_mul_of_nonneg_right (geometric_mirror hy h) hp.le
  rw [geom_sum_mul_neg] at hl
  have hu := pow_le_pow_left₀ (by positivity) hl 2
  rw [mul_pow,mul_pow,sq_sqrt (pow_nonneg hy _)] at hu
  rw [div_div,div_le_div_iff₀ (by positivity) (by positivity),pow_succ]
  rw [pow_succ y h] at hu
  linarith only [mul_le_mul_of_nonneg_left hu hy]

theorem geom_zero {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) (h d : ℕ) :
    ∑ i ∈ range (d+1), (y^(h+1))^i ≤ (1-y)⁻¹ := by
  have he := pow_lt_one₀ hy hy' (Nat.succ_ne_zero h)
  have ht := hasSum_geometric_of_lt_one (pow_nonneg hy _) he
  refine le_trans ?_ (inv_anti₀ (sub_pos.mpr hy') (sub_le_sub_left
    (pow_le_of_le_one hy hy'.le (Nat.succ_ne_zero h)) 1))
  exact ht.summable.sum_le_tsum _ (fun _ _ => by positivity) |>.trans_eq ht.tsum_eq

theorem geom_one {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) (h d : ℕ) :
    ∑ i ∈ range (d+1), (i:ℝ) * (y^(h+1))^i ≤ y/(1-y)^2 / ((h:ℝ)+1)^2 := by
  have hn : ‖y^(h+1)‖ < 1 := by
    rw [norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_lt_one₀ hy hy' (Nat.succ_ne_zero h)
  have ht := hasSum_coe_mul_geometric_of_norm_lt_one hn
  refine le_trans ?_ (geom_first hy hy' h)
  exact ht.summable.sum_le_tsum _ (fun _ _ => by positivity) |>.trans_eq ht.tsum_eq

theorem sum_inv_shift_sq (h : ℕ) : ∑ j ∈ range h, 1/((j:ℝ)+1)^2 ≤ 2 := by
  have ht (i : ℕ) : 1/((i:ℝ)+1)^2 ≤ 2*(1/((i:ℝ)+1) - 1/(((i+1:ℕ):ℝ)+1)) := by
    push_cast
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  have he := sum_le_sum (s:=range h) fun i _ => ht i
  rw [← mul_sum,sum_range_sub' (fun i : ℕ => 1/((i:ℝ)+1)),Nat.cast_zero,zero_add,div_one] at he
  linarith only [he,show 0 ≤ 1/((h:ℝ)+1) by positivity]

end
end Foulkes.FixedScale.Spatial
