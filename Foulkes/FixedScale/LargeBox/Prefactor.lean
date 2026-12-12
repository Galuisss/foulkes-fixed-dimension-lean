import Foulkes.FixedScale.LargeBox.Switch

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Real Filter Topology
noncomputable section
variable {r n d m e : ℕ} {x : Configuration r} (z : Saddle x n d) (y : Saddle x m e)
    {C A : ℝ}

def leadingBound (r : ℕ) (A C : ℝ) :=
  ∏ i : Fin (r+3), ∏ _j ∈ Ioi i, radiusConstant A C * changeBound r A C

def adjustmentBound (r : ℕ) (A C : ℝ) :=
  exp ((r+3:ℝ) * (log (radiusConstant A C) * (totalShift r+1)))

def factorBound (r : ℕ) (A C : ℝ) :=
  adjustmentBound r A C * leadingBound r A C * (C^2)^(r+3)

theorem leadingBound_pos (hA : 1 ≤ A) (hC : 1 ≤ C) : 0 < leadingBound r A C := by
  have := zero_lt_one.trans_le (radiusConstant_ge hA hC)
  have := zero_lt_one.trans_le hA
  have := zero_lt_one.trans_le hC
  have := edgeConstant_pos (r:=r) hA
  exact prod_pos fun _ _ => prod_pos fun _ _ => by unfold changeBound; positivity

theorem factorBound_pos (hA : 1 ≤ A) (hC : 1 ≤ C) : 0 < factorBound r A C :=
  mul_pos (mul_pos (exp_pos _) (leadingBound_pos hA hC))
    (pow_pos (sq_pos_of_pos (zero_lt_one.trans_le hC)) _)

theorem compare_leading (h : z.Comparable y C) (hz : z.Regular A) (hy : y.Regular A) :
    z.leading ≤ leadingBound r A C * y.leading := by
  unfold leadingBound leading
  rw [← prod_mul_distrib]
  apply prod_le_prod₀ (fun i _ => (prod_pos (fun j hj => z.gap_pos hz (mem_Ioi.mp hj))).le)
  intro i _
  rw [← prod_mul_distrib]
  exact prod_le_prod₀ (fun j hj => (z.gap_pos hz (mem_Ioi.mp hj)).le)
    (fun j hj => z.compare_gap y h hz hy (mem_Ioi.mp hj))

theorem compare_adjustment (h : z.Comparable y C) (hz : z.Regular A) (hy : y.Regular A) :
    exp (adjustment x z.v) ≤ adjustmentBound r A C * exp (adjustment x y.v) := by
  have hp := zero_lt_one.trans_le (radiusConstant_ge hz.one h.1)
  have hu (i) : |z.v i-y.v i| ≤ log (radiusConstant A C) := by
    have h₁ := z.compare_radius y h hz i
    have h₂ := y.compare_radius z (z.comparable_symm y h) hy i
    have t₁ := log_le_log (exp_pos _) h₁
    have t₂ := log_le_log (exp_pos _) h₂
    rw [log_mul hp.ne' (exp_pos _).ne',log_exp,log_exp] at t₁ t₂
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [adjustmentBound,← exp_add,exp_le_exp,← sub_le_iff_le_add,adjustment,adjustment,← sum_sub_distrib]
  have hh (i) :
      z.v i*(weight x i-extraction x i) - y.v i*(weight x i-extraction x i) ≤
        log (radiusConstant A C) * (totalShift r+1) := by
    rw [← sub_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (hu i) (adjustment_bound x i) (abs_nonneg _) (log_nonneg (radiusConstant_ge hz.one h.1))
  have hm := sum_le_sum (s:=univ) fun i _ => hh i
  simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] using hm

theorem compare_sizes_prod (h : z.Comparable y C) :
    ∏ i, z.sizes i ≤ (C^2)^(r+3) * ∏ i, y.sizes i := by
  have hu := prod_le_prod₀ (s:=univ) (fun i _ => (z.sizes_pos i).le)
    (fun i _ => z.compare_sizes y h i)
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using hu

/-- All radius and Jacobian factors for the two degree orders are
uniformly comparable, including on every row wall. -/
theorem compare_prefactor (h : z.Comparable y C) (hz : z.Regular A) (hy : y.Regular A) :
    z.prefactor ≤ factorBound r A C * y.prefactor := by
  have hs := z.sizes_prod_pos
  have ht := y.sizes_prod_pos
  have hl := z.leading_pos hz
  have hr := y.leading_pos hy
  have hf := mul_le_mul (z.compare_adjustment y h hz hy) (z.compare_leading y h hz hy) hl.le
    (by unfold adjustmentBound; positivity)
  have hb := leadingBound_pos (r:=r) hz.one h.1
  have hu := mul_le_mul hf (y.compare_sizes_prod z (z.comparable_symm y h)) ht.le
    (by unfold adjustmentBound; positivity)
  rw [prefactor,prefactor,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),factorBound]
  convert mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ (2*π)^(r+3)) using 1 <;> ac_rfl

end
end Foulkes.FixedScale.LargeBox.Saddle
