import Foulkes.FixedScale.Color.Boxes

namespace Foulkes.FixedScale.Color
open Real Finset Foulkes.Finite
noncomputable section
variable {a b r : ℕ} {q θ δ : ℝ} {v : Fin (r+2) → ℝ}

theorem parameter_bound (hv : ∀ i : Fin r, v i.succ.succ ≤ -δ) (f : Fin r → ℕ) :
    parameter q v f ≤ q + (size f:ℝ)*(-δ) := by
  unfold parameter size
  rw [Nat.cast_sum,sum_mul]
  exact add_le_add le_rfl (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hv i) (Nat.cast_nonneg _))

theorem parameter_neg (hq : q < 0) (hδ : 0 < δ)
    (hv : ∀ i : Fin r, v i.succ.succ ≤ -δ) (f : Fin r → ℕ) :
    parameter q v f < 0 :=
  (parameter_bound hv f).trans_lt (add_neg_of_neg_of_nonpos hq
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (neg_nonpos.mpr hδ.le)))

def tailBound (r : ℕ) (δ : ℝ) :=
  (2/δ / (1-exp (-δ))) * ((1-exp (-δ/2))⁻¹)^r

theorem weighted_term (hq : q < 0) (hδ : 0 < δ)
    (hv : ∀ i : Fin r, v i.succ.succ ≤ -δ) (f : Fin r → ℕ) :
    (size f:ℝ)*binaryDensity (parameter q v f) ≤
      (2/δ / (1-exp (-δ))) * ∏ i, exp (-δ/2) ^ f i := by
  have he : ∏ i, exp (-δ/2) ^ f i = exp (size f * (-δ/2)) := by
    simp only [size,Nat.cast_sum,sum_mul,exp_sum,exp_nat_mul]
  rw [he]
  have hden : 0 < 1-exp (-δ) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  by_cases hs : size f = 0
  · rw [hs,Nat.cast_zero,zero_mul]
    positivity
  have h₁ : (1:ℝ) ≤ size f := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hs)
  have hu : parameter q v f ≤ (size f:ℝ)*(-δ) :=
    (parameter_bound hv _).trans (by linarith)
  have h₂ : parameter q v f ≤ -δ := hu.trans (by nlinarith)
  have h₃ := (sub_le_sub_left (exp_le_exp.mpr h₂) 1)
  have h₄ : (size f:ℝ) ≤ 2/δ * exp (size f*(δ/2)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
    linarith only [add_one_le_exp (size f*(δ/2))]
  unfold binaryDensity
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  apply div_le_div₀ (by positivity) _ hden h₃
  refine (mul_le_mul h₄ (exp_le_exp.mpr hu) (exp_pos _).le (by positivity)).trans_eq ?_
  rw [mul_assoc,← exp_add]
  congr 2
  ring

theorem tail_sum (hq : q < 0) (hδ : 0 < δ)
    (hv : ∀ i : Fin r, v i.succ.succ ≤ -δ) (b : ℕ) :
    ∑ f ∈ box r b, (size f:ℝ)*binaryDensity (parameter q v f) ≤ tailBound r δ := by
  have h := sum_le_sum (s:=box r b) fun f _ => weighted_term hq hδ hv f
  have hden : 0 < 1-exp (-δ) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  rw [← mul_sum] at h
  have hsum := geometric_weight_sum_le (D:=b) (box r b)
    (fun f hf i => Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hf i)))
    (y:=fun _ => exp (-δ/2)) (fun _ => (exp_pos _).le)
    (fun _ => exp_lt_one_iff.mpr (by linarith))
  rw [prod_const,card_univ,Fintype.card_fin] at hsum
  exact h.trans (mul_le_mul_of_nonneg_left hsum (by positivity))

end
end Foulkes.FixedScale.Color
