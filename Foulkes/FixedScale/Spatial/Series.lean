import Foulkes.FixedScale.Spatial.Upper
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology
noncomputable section
variable {k d : ℕ} {v : Fin k → ℝ} {u : ℝ}

theorem geom_ratio {x : ℝ} (hx : 0 < x) (hx' : x < 1) (h : ℕ) :
    x^(h+1) / (1-x^(h+1)) ≤ (1-x)⁻¹ * (√x)^(h+1) / ((h:ℝ)+1) := by
  have hp := sub_pos.mpr hx'
  have hq := sub_pos.mpr (pow_lt_one₀ hx.le hx' (Nat.succ_ne_zero h))
  have hl := mul_le_mul_of_nonneg_right (geometric_mirror hx.le h) hp.le
  have hpow : √(x^h) = (√x)^h := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),← pow_mul,mul_comm h,pow_mul,sq_sqrt hx.le]
  rw [geom_sum_mul_neg,hpow] at hl
  have hf : √x ≤ 1 := by simpa using Real.sqrt_le_sqrt hx'.le
  have ht : ((h:ℝ)+1)*(√x)^(h+1)*(1-x) ≤ 1-x^(h+1) := by
    rw [pow_succ (√x)]
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (by positivity) hf) (by positivity)) hp.le) hl
  have he : x^(h+1) = ((√x)^(h+1))^2 := by rw [← pow_mul,mul_comm, pow_mul,sq_sqrt hx.le]
  rw [div_le_div_iff₀ hq (by positivity),inv_mul_eq_div,div_mul_eq_mul_div,
    le_div_iff₀ hp]
  nth_rw 1 [he]
  rw [show h.succ = h+1 from rfl]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (√x)^(h+1)))

theorem log_series {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) :
    HasSum (fun h : ℕ => x^(h+1) / ((h:ℝ)+1)) (-log (1-x)) := by
  have hp : ‖-(x:ℂ)‖ < 1 := by rw [norm_neg,Complex.norm_real,norm_eq_abs,abs_of_nonneg hx];exact hx'
  have ht := (Complex.hasSum_taylorSeries_log hp).neg
  have he (n : ℕ) : -((-1:ℂ)^(n+1)*(-(x:ℂ))^n/n) = (x:ℂ)^n/n := by
    rw [neg_pow (x:ℂ),pow_succ (-1) n]
    have hsign : ((-1:ℂ)^n)*(-1)*(((-1:ℂ)^n)*(x:ℂ)^n) = -((x:ℂ)^n) := by
      calc
        _ = -(((-1:ℂ)^(n*2))*(x:ℂ)^n) := by rw [pow_mul,pow_two]; ring
        _ = _ := by rw [Nat.mul_comm,pow_mul]; norm_num
    rw [hsign,neg_div,neg_neg]
  simp_rw [he,← sub_eq_add_neg] at ht
  apply Complex.hasSum_ofReal.mp
  simpa only [sum_range_one,Nat.cast_zero,pow_zero,div_zero,sub_zero,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,Nat.cast_add,
    Nat.cast_one,Complex.ofReal_neg,Complex.ofReal_log (sub_pos.mpr hx').le,Complex.ofReal_sub]
    using (hasSum_nat_add_iff' 1).mpr ht

theorem sqrt_sum {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (m : ℕ) :
    ∑ h ∈ range m, (√x)^(h+1)/((h:ℝ)+1) ≤ log (2*(1-x)⁻¹) := by
  have hr : √x < 1 := by simpa using Real.sqrt_lt_sqrt hx hx'
  have ht := log_series (sqrt_nonneg x) hr
  refine (ht.summable.sum_le_tsum (range m) (fun _ _ => by positivity)).trans
    (ht.tsum_eq.trans_le ?_)
  rw [← log_inv]
  apply log_le_log (by have := sub_pos.mpr hr;positivity)
  have hp := sub_pos.mpr hx'
  have hq := sub_pos.mpr hr
  field_simp
  linarith only [sq_nonneg (1-√x),sq_sqrt hx]

theorem product_linear {ι : Type*} (s : Finset ι) (f b : ι → ℝ) {q : ℝ}
    (hq : 1 ≤ q) (hf : ∀ i, 0 ≤ f i) (hb : ∀ i, f i*q ≤ b i) :
    (∏ i ∈ s, (1+f i)) - 1 ≤ (∑ i ∈ s, f i) + (∏ i ∈ s, (1+b i)) / q^2 := by
  classical
  have hp := zero_lt_one.trans_le hq
  have h₁ (i) : 0 ≤ b i := le_trans (mul_nonneg (hf _) hp.le) (hb i)
  have h₂ (i) : f i ≤ b i := (le_mul_of_one_le_right (hf i) hq).trans (hb i)
  have aux (s : Finset ι) :
      ((∏ i ∈ s,(1+f i))-1)*q ≤ (∏ i ∈ s,(1+b i))-1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi,prod_insert hi]
      have hle := prod_le_prod₀ (s:=s) (fun j _ => le_add_of_nonneg_of_le zero_le_one (hf j))
        (fun j _ => add_le_add le_rfl (h₂ j))
      have ht := mul_le_mul (hb i) hle (prod_nonneg fun j _ => add_nonneg zero_le_one (hf _)) (h₁ _)
      linarith only [ih,ht]
  induction s using Finset.induction_on with
  | empty => simpa using (show 0 ≤ 1/q^2 by positivity)
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,prod_insert hi]
    have hpos : 0 ≤ ∏ j ∈ s,(1+f j) - 1 := sub_nonneg.mpr
      (one_le_prod₀ fun j _ => le_add_of_nonneg_right (hf j))
    have ht := mul_le_mul (hb i) (aux s) (mul_nonneg hpos hp.le) (h₁ i)
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)] at ih ⊢
    linarith only [ih,ht,h₁ i]

end
end Foulkes.FixedScale.Spatial
