import Foulkes.Transition.CountMesh
import Foulkes.Transition.ColorConstant

namespace Foulkes.FixedScale.Transition

open Finset Real
open scoped BigOperators Classical
noncomputable section

variable {ι : Type*} [Fintype ι]

private theorem colorWeight_le_uniform (q : ι → ℝ) {ρ : ℝ} (hρ' : ρ < 1)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ ρ) {f : ι → ℕ} (hf : f ≠ 0) :
    colorWeight q f ≤ ρ := by
  obtain ⟨i,hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra! h
    exact hf (funext h)
  rw [colorWeight,← prod_erase_mul _ _ (mem_univ i)]
  have hpow : q i^f i ≤ q i := by
    simpa only [pow_one] using
      (pow_le_pow_of_le_one (hq i) ((hq' i).trans hρ'.le) (Nat.one_le_iff_ne_zero.mpr hi))
  exact (mul_le_of_le_one_left (pow_nonneg (hq i) _) (prod_le_one₀ (fun j _ => pow_nonneg (hq j) _)
    (fun j _ => pow_le_one₀ (hq j) ((hq' j).trans hρ'.le)))).trans (hpow.trans (hq' i))

/-- Truncated logarithm of the positive-color constant at count radius z. -/
def mediumColorLog (z : ℝ) (q : ι → ℝ) (d : ℕ) : ℝ :=
  ∑ f ∈ colorShell ι d, -log (1-z*colorWeight q f)

/-- The rectangular count sum separates the exactly integrated
one-dimensional progression from its color multiplicity. -/
def mediumColorMean (x z : ℝ) (q : ι → ℝ) (d : ℕ) : ℝ :=
  ∑ f ∈ colorShell ι d, ∑ j ∈ range (d+1-(∑ i, f i)), axisMean x (z*colorWeight q f) j

private theorem mul_colorWeight_div (x : ℝ) (hx : x ≠ 0) (q : ι → ℝ) (f : ι → ℕ) :
    x^(∑ i, f i)*colorWeight (fun i => q i/x) f = colorWeight q f := by
  rw [colorWeight,colorWeight,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [← mul_pow,mul_comm x,div_mul_cancel₀ _ hx]

/-- Uniform error in the positive-color mean near count radius one.
The mesh error and the truncation error are explicit geometric terms. -/
theorem mediumColorMean_bounds {x z ρ : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ ρ*x) (d : ℕ) :
    mediumColorLog z q d - z*x^d/(1-ρ)*((∏ i, (1-q i/x)⁻¹)-1) ≤
      (-log x)*mediumColorMean x z q d ∧
    (-log x)*mediumColorMean x z q d ≤
      mediumColorLog z q d + (-log x)*z/(1-ρ)*((∏ i, (1-q i)⁻¹)-1) := by
  have hqρ (i : ι) : q i ≤ ρ := (hq' i).trans (mul_le_of_le_one_right hρ hx'.le)
  have hqD (i : ι) : q i/x ≤ ρ := (div_le_iff₀ hx).mpr (hq' i)
  have hw f (hf : f ∈ colorShell ι d) : 0 ≤ z*colorWeight q f ∧ z*colorWeight q f ≤ ρ := by
    have hw0 := colorWeight_nonneg q hq f
    exact ⟨mul_nonneg hz hw0,(mul_le_of_le_one_left hw0 hz').trans
      (colorWeight_le_uniform q hρ' hq hqρ (mem_colorShell f d |>.mp hf).1)⟩
  have hqD0 (i : ι) : 0 ≤ q i/x := div_nonneg (hq i) hx.le
  have hsum := colorWeight_partial_sum_bound q hq (fun i => (hqρ i).trans_lt hρ') d
  have hsumD := colorWeight_partial_sum_bound (fun i => q i/x) hqD0 (fun i => (hqD i).trans_lt hρ') d
  have hscale : 0 ≤ -log x := neg_nonneg.mpr (log_neg hx hx').le
  have hlow f (hf : f ∈ colorShell ι d) :
      -log (1-z*colorWeight q f) -
        z*x^d/(1-ρ)*colorWeight (fun i => q i/x) f ≤
      (-log x)*(∑ j ∈ range (d+1-(∑ i, f i)), axisMean x (z*colorWeight q f) j) := by
    let s := ∑ i, f i
    let w := z*colorWeight q f
    have hs : s ≤ d := (mem_colorShell f d).mp hf |>.2
    obtain ⟨hw0,hw1⟩ := hw f hf
    have hm := (axisMean_log_gap hx hx' hw0 (hw1.trans_lt hρ') (d-s)).1
    have hcut : w*x^(d-s) ≤ ρ :=
      (mul_le_of_le_one_right hw0 (pow_le_one₀ hx.le hx'.le)).trans hw1
    have hcut_nn : 0 ≤ w*x^(d-s) := mul_nonneg hw0 (pow_nonneg hx.le _)
    have h := (log_one_sub_difference hcut_nn (hcut.trans_lt hρ')).2
    simp only [sub_zero,log_one,zero_sub] at h
    have h' := h.trans (div_le_div_of_nonneg_left hcut_nn (sub_pos.mpr hρ') (sub_le_sub_left hcut _))
    have he : w*x^(d-s) = z*x^d*colorWeight (fun i => q i/x) f := by
      calc
        _ = z*x^(d-s)*colorWeight q f := by unfold w; ring
        _ = z*x^(d-s)*(x^s*colorWeight (fun i => q i/x) f) := by
          rw [show x^s*colorWeight (fun i => q i/x) f = colorWeight q f from mul_colorWeight_div x hx.ne' q f]
        _ = _ := by rw [← mul_assoc, mul_assoc z, ← pow_add,Nat.sub_add_cancel hs]
    have htail : -log (1-w*x^(d-s)) ≤ z*x^d/(1-ρ)*colorWeight (fun i => q i/x) f := by
      rw [div_mul_eq_mul_div,← he]
      exact h'
    rw [show d+1-(∑ i, f i)=d-s+1 by dsimp [s]; omega]
    change -log (1-w) - _ ≤ (-log x)*(∑ j ∈ range (d-s+1), axisMean x w j)
    linarith only [htail,hm]
  have hupp f (hf : f ∈ colorShell ι d) :
      (-log x)*(∑ j ∈ range (d+1-(∑ i, f i)), axisMean x (z*colorWeight q f) j) ≤
      -log (1-z*colorWeight q f) + (-log x)*z/(1-ρ)*colorWeight q f := by
    let s := ∑ i, f i
    let w := z*colorWeight q f
    have hs : s ≤ d := (mem_colorShell f d).mp hf |>.2
    obtain ⟨hw0,hw1⟩ := hw f hf
    have hm := (axisMean_log_gap hx hx' hw0 (hw1.trans_lt hρ') (d-s)).2
    have hcut : w*x^(d-s) ≤ ρ :=
      (mul_le_of_le_one_right hw0 (pow_le_one₀ hx.le hx'.le)).trans hw1
    have hlog : log (1-w*x^(d-s)) ≤ 0 :=
      log_nonpos (sub_pos.mpr (hcut.trans_lt hρ')).le (sub_le_self _ (mul_nonneg hw0 (pow_nonneg hx.le _)))
    have hquot := div_le_div_of_nonneg_left (mul_nonneg hscale hw0)
      (sub_pos.mpr hρ') (sub_le_sub_left hw1 1)
    have he : (-log x)*w/(1-ρ) = (-log x)*z/(1-ρ)*colorWeight q f := by
      unfold w
      ring
    rw [he] at hquot
    rw [show d+1-(∑ i, f i)=d-s+1 by dsimp [s]; omega]
    change (-log x)*(∑ j ∈ range (d-s+1), axisMean x w j) ≤ _
    linarith only [hm,hlog,hquot]
  unfold mediumColorLog mediumColorMean
  rw [mul_sum]
  constructor
  · have hh := sum_le_sum hlow
    rw [sum_sub_distrib,← mul_sum] at hh
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hsumD (by positivity)) _).trans hh
  · have hh := sum_le_sum hupp
    conv at hh => rhs; rw [sum_add_distrib,← mul_sum]
    exact hh.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hsum (div_nonneg (mul_nonneg hscale hz) (sub_pos.mpr hρ').le)) _)

/-- Uniform near-pole approximation for the actual positive-color
mean in the count interpolation. -/
theorem positiveCountMean_medium_bounds {r : ℕ} (d : ℕ) (v : Fin (r+3) → ℝ)
    (h0 : v 0 = 0) (hv : ∀ i : Fin (r+2), v i.succ < 0)
    {ξ ρ : ℝ} (hξ : ξ ≤ 0) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (hq : ∀ i : Fin (r+1), exp (v i.succ.succ) ≤ ρ*exp (v (Fin.succ 0))) :
    let x := exp (v (Fin.succ 0))
    let z := exp ξ
    let q := fun i : Fin (r+1) => exp (v i.succ.succ)
    mediumColorLog z q d - z*x^d/(1-ρ)*((∏ i, (1-q i/x)⁻¹)-1) ≤
      (-v (Fin.succ 0))*positiveCountMean d (fun i => exp (v i.succ)) ξ ∧
    (-v (Fin.succ 0))*positiveCountMean d (fun i => exp (v i.succ)) ξ ≤
      mediumColorLog z q d + (-v (Fin.succ 0))*z/(1-ρ)*((∏ i, (1-q i)⁻¹)-1) := by
  dsimp only
  rw [positiveCountMean_eq_mesh d v h0 hv hξ]
  have h := mediumColorMean_bounds (exp_pos _) (exp_lt_one_iff.mpr (hv 0)) (exp_pos ξ).le
    (exp_le_one_iff.mpr hξ) hρ hρ' (fun i : Fin (r+1) => exp (v i.succ.succ))
    (fun i => (exp_pos (v i.succ.succ)).le) hq d
  rw [log_exp] at h
  exact h

/-- A single doubled color already separates the color constant in the
count equation from the unit-color expression in the shell bound. -/
theorem mediumColorLog_exp_gap (q : ι → ℝ) {z ρ : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hρ' : ρ < 1) (hq : ∀ i, 0 < q i) (hq' : ∀ i, q i ≤ ρ)
    (i₀ : ι) {d : ℕ} (hd : 2 ≤ d) :
    (∏ i, (1-z*q i)⁻¹) * (1-(z*q i₀)^2)⁻¹ ≤ exp (mediumColorLog z q d) := by
  have hqz i : 0 < z*q i := mul_pos hz (hq i)
  have hqz' i : z*q i < 1 :=
    ((mul_le_of_le_one_left (hq i).le hz').trans (hq' i)).trans_lt hρ'
  apply (positiveColorConstant_gap (fun i => z*q i) hqz hqz' i₀ hd).trans
  rw [mediumColorLog,exp_sum,positiveColorConstant]
  have hw f (hf : f ∈ colorShell ι d) :
      colorWeight (fun i => z*q i) f ≤ z*colorWeight q f ∧ z*colorWeight q f < 1 := by
    have hf0 := (mem_colorShell f d).mp hf |>.1
    have hfpos : 0 < ∑ i, f i := by
      obtain ⟨i,hi⟩ : ∃ i, f i ≠ 0 := by by_contra! h; exact hf0 (funext h)
      exact (Nat.pos_of_ne_zero hi).trans_le
        (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
    constructor
    · rw [colorWeight]
      simp_rw [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [pow_one] using (pow_le_pow_of_le_one hz.le hz' hfpos))
        (colorWeight_nonneg q (fun i => (hq i).le) f)
    · exact ((mul_le_of_le_one_left (colorWeight_nonneg q (fun i => (hq i).le) f) hz').trans
        (colorWeight_le_uniform q hρ' (fun i => (hq i).le) hq' hf0)).trans_lt hρ'
  apply prod_le_prod₀
  · intro i hi
    have hi' := hw i hi
    exact inv_nonneg.mpr (sub_nonneg.mpr (hi'.1.trans hi'.2.le))
  · intro i hi
    have hi' := hw i hi
    rw [exp_neg,exp_log (sub_pos.mpr hi'.2)]
    exact inv_anti₀ (sub_pos.mpr hi'.2) (sub_le_sub_left hi'.1 1)

end
end Foulkes.FixedScale.Transition
