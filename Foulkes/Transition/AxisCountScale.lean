import Foulkes.Transition.CountCenter

namespace Foulkes.FixedScale.Transition

open Finset Real
open scoped BigOperators
noncomputable section

private theorem neg_div_one_sub_exp_le {v : ℝ} (hv : v < 0) :
    (-v)/(1-exp v) ≤ 1-v := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-v)) (exp_pos v).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  rw [div_le_iff₀ (sub_pos.mpr (exp_lt_one_iff.mpr hv))]
  linarith only [h]

/-- The count radius selected by the Gaussian-binomial numerator is
exponentially close to one in the retained interior count window. -/
theorem abs_axisCountDeriv_le {v : ℝ} (hv : v < 0) (hv' : -1 ≤ v)
    (d n : ℕ) (s : ℝ) (hsmall : exp (v*((n:ℝ)-s+1)) ≤ 1/2) :
    |axisCountDeriv v d n s| ≤ 4*exp (v*((n:ℝ)-s+1)) := by
  let W := exp (v*((n:ℝ)-s+1))
  have hA (i : ℕ) : exp (v*((n:ℝ)+i-s+1)) = W*exp v^i := by
    rw [← exp_nat_mul,← exp_add]
    congr 1
    ring
  have hratio (i : ℕ) : exp (v*((n:ℝ)+i-s+1)) ≤ 1/2 := by
    rw [hA i]
    exact (mul_le_of_le_one_right (exp_pos _).le
      (pow_le_one₀ (exp_pos v).le (exp_le_one_iff.mpr hv.le))).trans hsmall
  have hn (i : ℕ) : 0 ≤ binaryDensity (v*((n:ℝ)+i-s+1)) := by
    unfold binaryDensity
    exact div_nonneg (exp_pos _).le (by linarith only [hratio i])
  have h (i : ℕ) : binaryDensity (v*((n:ℝ)+i-s+1)) ≤ 2*(W*exp v^i) := by
    unfold binaryDensity
    have hi : 0 < 1-exp (v*((n:ℝ)+i-s+1)) := by linarith only [hratio i]
    rw [div_le_iff₀ hi]
    change exp (v*((n:ℝ)+i-s+1)) ≤ 2*(W*exp v^i)*(1-exp (v*((n:ℝ)+i-s+1)))
    rw [hA i]
    have hφ : 1 ≤ 2*(1-W*exp v^i) := by
      have hi := hratio i
      rw [hA i] at hi
      linarith only [hi]
    rw [show 2*(W*exp v^i)*(1-W*exp v^i) = (W*exp v^i)*(2*(1-W*exp v^i)) by ring]
    exact le_mul_of_one_le_right (by positivity) hφ
  have hS : ∑ i ∈ range d, exp v^i ≤ (1-exp v)⁻¹ := by
    rw [← tsum_geometric_of_lt_one (exp_pos v).le (exp_lt_one_iff.mpr hv)]
    exact (summable_geometric_of_lt_one (exp_pos v).le (exp_lt_one_iff.mpr hv)).sum_le_tsum _
      (fun _ _ => by positivity)
  rw [axisCountDeriv,abs_mul,abs_of_neg hv,abs_of_nonneg (sum_nonneg fun i _ => hn i)]
  calc
    _ ≤ (-v) * (∑ i ∈ range d, 2*(W*exp v^i)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (neg_nonneg.mpr hv.le)
    _ ≤ 2*W*((-v)/(1-exp v)) := by
      simp only [← mul_assoc,← mul_sum]
      rw [show (-v)*2*W*(∑ i ∈ range d, exp v^i) =
        2*W*((-v)*(∑ i ∈ range d, exp v^i)) by ring]
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS (neg_nonneg.mpr hv.le)) (by positivity)
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (neg_div_one_sub_exp_le hv) (by positivity : 0 ≤ 2*W)).trans ?_
      rw [show 4 * exp (v*((n:ℝ)-s+1)) = (2*W)*2 by unfold W; ring]
      exact mul_le_mul_of_nonneg_left (by linarith only [hv']) (by positivity)

/-- In the logarithmic transition regime, the interior count radius
is polynomially close to one, uniformly in the interpolation parameter. -/
theorem abs_interpolatedCountTilt_le_rpow {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    {v t s C δ : ℝ} (hv : v < 0) (hv' : -1 ≤ v)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hδ : 0 ≤ δ)
    (hH : C*log a ≤ -v*(a:ℝ)) (hs : s ≤ (1-δ)*a)
    (hsmall : (a:ℝ)^(-(δ*C)) ≤ 1/2) :
    |interpolatedCountTilt a b v t s| ≤ 4*(a:ℝ)^(-(δ*C)) := by
  have hExp (n : ℕ) (hn : a ≤ n) : exp (v*((n:ℝ)-s+1)) ≤ (a:ℝ)^(-(δ*C)) := by
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr ha)]
    apply exp_le_exp.mpr
    have hN : (a:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
    have hA : δ*(a:ℝ) ≤ (n:ℝ)-s+1 := by
      linarith only [hs,hN]
    have hB := mul_le_mul_of_nonpos_left hA hv.le
    have hC := mul_le_mul_of_nonneg_left hH hδ
    linarith only [hB,hC]
  have hA := (abs_axisCountDeriv_le hv hv' a b s ((hExp b hab).trans hsmall)).trans
    (mul_le_mul_of_nonneg_left (hExp b hab) (by positivity))
  have hB := (abs_axisCountDeriv_le hv hv' b a s ((hExp a le_rfl).trans hsmall)).trans
    (mul_le_mul_of_nonneg_left (hExp a le_rfl) (by positivity))
  unfold interpolatedCountTilt
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht'),abs_of_nonneg ht]
  exact (add_le_add (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left hB ht)).trans_eq (by ring)

end
end Foulkes.FixedScale.Transition
