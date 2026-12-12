import Foulkes.Transition.AxisGap
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi

namespace Foulkes.FixedScale.Transition

open Finset
open scoped Classical BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Positive colors of total size at most h. -/
def colorShell (ι : Type*) [Fintype ι] (h : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset (fun _ : ι => range (h+1))).filter (fun α => α ≠ 0 ∧ ∑ i, α i ≤ h)

theorem mem_colorShell (α : ι → ℕ) (h : ℕ) :
    α ∈ colorShell ι h ↔ α ≠ 0 ∧ ∑ i, α i ≤ h := by
  rw [colorShell,mem_filter]
  constructor
  · exact And.right
  · intro hα
    refine ⟨Fintype.mem_piFinset.mpr (fun i => mem_range.mpr ?_),hα⟩
    have hle : α i ≤ ∑ j, α j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega

def colorWeight (q : ι → ℝ) (α : ι → ℕ) : ℝ := ∏ i, q i ^ α i

theorem colorWeight_nonneg (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (α : ι → ℕ) :
    0 ≤ colorWeight q α := prod_nonneg (fun i _ => pow_nonneg (hq i) _)

theorem colorWeight_le_one (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i ≤ 1)
    (α : ι → ℕ) : colorWeight q α ≤ 1 :=
  prod_le_one₀ (fun i _ => pow_nonneg (hq i) _) (fun i _ => pow_le_one₀ (hq i) (hq' i))

theorem colorWeight_partial_sum_bound (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i)
    (hq' : ∀ i, q i < 1) (h : ℕ) :
    (∑ α ∈ colorShell ι h, colorWeight q α) ≤ (∏ i, (1-q i)⁻¹)-1 := by
  let B := Fintype.piFinset (fun _ : ι => range (h+1))
  have h0 : (0 : ι → ℕ) ∈ B := by
    apply Fintype.mem_piFinset.mpr
    intro i
    simp
  have he : colorShell ι h ⊆ B.erase (0 : ι → ℕ) := by
    intro α hα
    exact mem_erase.mpr ⟨(mem_colorShell α h).mp hα |>.1, (mem_filter.mp hα).1⟩
  have hB : (∑ α ∈ B, colorWeight q α) ≤ ∏ i, (1-q i)⁻¹ := by
    rw [show (∑ α ∈ B, colorWeight q α) = ∏ i, ∑ k ∈ range (h+1), q i^k from
      (Finset.prod_univ_sum _ (fun i k => q i^k)).symm]
    apply Finset.prod_le_prod₀
    · intro i _
      exact sum_nonneg (fun k _ => pow_nonneg (hq i) _)
    · intro i _
      rw [geom_sum_eq (hq' i).ne]
      rw [show (q i^(h+1)-1)/(q i-1) = (1-q i^(h+1))/(1-q i) by
        have h₁ : q i - 1 ≠ 0 := sub_ne_zero.mpr (hq' i).ne
        have h₂ : 1 - q i ≠ 0 := sub_ne_zero.mpr (hq' i).ne'
        field_simp [h₁,h₂]
        ring, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by have := pow_nonneg (hq i) (h+1); linarith) (by linarith [hq' i])
  have hD : (∑ α ∈ B.erase (0:ι→ℕ), colorWeight q α) + 1 ≤ ∏ i, (1-q i)⁻¹ := by
    simpa only [← sum_erase_add B _ h0,colorWeight,Pi.zero_apply,pow_zero,prod_const_one] using hB
  have hh := sum_le_sum_of_subset_of_nonneg he (fun α _ _ => colorWeight_nonneg q hq α)
  linarith

/-- Logarithmic contribution of the positive colors in a shell of degree h. -/
def positiveColorShell (x z : ℝ) (q : ι → ℝ) (h : ℕ) : ℝ :=
  ∑ α ∈ colorShell ι h, -Real.log (1-z*x^h*colorWeight q α)

/-- Bounding each logarithmic term by its weight over the smallest
denominator leaves only a finite product of geometric sums. -/
theorem positiveColorShell_bound {x z : ℝ} (hx : 0 < x) (hx' : x < 1) (hz : 0 ≤ z)
    (hz' : z ≤ 1) (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i < 1)
    {d h : ℕ} (hd : 0 < d) (hdh : d ≤ h) :
    0 ≤ positiveColorShell x z q h ∧
    positiveColorShell x z q h ≤
      (z*x^h/(1-z*x^d))*((∏ i, (1-q i)⁻¹)-1) := by
  have hzxd : z*x^d < 1 :=
    (mul_le_of_le_one_left (pow_nonneg hx.le _) hz').trans_lt
      (pow_lt_one₀ hx.le hx' hd.ne')
  have hpow : x^h ≤ x^d := pow_le_pow_of_le_one hx.le hx'.le hdh
  have hw (α : ι → ℕ) : 0 ≤ z*x^h*colorWeight q α ∧ z*x^h*colorWeight q α ≤ z*x^d := by
    have hqα := colorWeight_le_one q hq (fun i => (hq' i).le) α
    have hzh : 0 ≤ z*x^h := mul_nonneg hz (pow_nonneg hx.le _)
    exact ⟨mul_nonneg hzh (colorWeight_nonneg q hq α),
      (mul_le_of_le_one_right hzh hqα).trans (mul_le_mul_of_nonneg_left hpow hz)⟩
  constructor
  · apply sum_nonneg
    intro α _
    obtain ⟨h₀,h₁⟩ := hw α
    have h := (log_one_sub_difference h₀ (h₁.trans_lt hzxd)).1
    simp only [sub_zero,div_one,Real.log_one,zero_sub] at h
    exact h₀.trans h
  · calc
      _ ≤ ∑ α ∈ colorShell ι h, (z*x^h/(1-z*x^d))*colorWeight q α := by
        apply sum_le_sum
        intro α _
        obtain ⟨h₀,h₁⟩ := hw α
        have h := (log_one_sub_difference h₀ (h₁.trans_lt hzxd)).2
        simp only [Real.log_one,sub_zero,zero_sub] at h
        refine h.trans ?_
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left h₀ (by linarith) (sub_le_sub_left h₁ _)
      _ = _ := by rw [← mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (colorWeight_partial_sum_bound q hq hq' h)
        (div_nonneg (mul_nonneg hz (pow_nonneg hx.le _)) (by linarith))


theorem geometric_shell_sum {x : ℝ} (hx : x ≠ 1) {a b : ℕ} (hab : a ≤ b) :
    (∑ h ∈ Ico (a+1) (b+1), x^h) = x^(a+1)*(1-x^(b-a))/(1-x) := by
  rw [sum_Ico_eq_sub _ (Nat.succ_le_succ hab),geom_sum_eq hx,geom_sum_eq hx]
  rw [show x^(b+1) = x^(a+1)*x^(b-a) by
    rw [← pow_add,show a+1+(b-a)=b+1 by omega]]
  have h₁ := sub_ne_zero.mpr hx
  have h₂ := sub_ne_zero.mpr hx.symm
  field_simp [h₁,h₂]
  ring

/-- The entire change of positive-color pressure across the added degree
shells is bounded by a geometric tail. -/
theorem positiveColorShell_sum_bound {x z : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i < 1)
    {a b : ℕ} (hab : a ≤ b) :
    (∑ h ∈ Ico (a+1) (b+1), positiveColorShell x z q h) ≤
      (z*x^(a+1)*(1-x^(b-a))/((1-x)*(1-z*x^(a+1))))*((∏ i, (1-q i)⁻¹)-1) := by
  let δ := 1-z*x^(a+1)
  let B := (∏ i, (1-q i)⁻¹)-1
  calc
    _ ≤ ∑ h ∈ Ico (a+1) (b+1), z*x^h/δ*B :=
      sum_le_sum (fun h hh =>
        (positiveColorShell_bound hx hx' hz hz' q hq hq' (Nat.succ_pos a) (mem_Ico.mp hh).1).2)
    _ = (z/δ*B) * ∑ h ∈ Ico (a+1) (b+1), x^h := by
      rw [mul_sum]
      apply sum_congr rfl
      intro h _
      ring
    _ = _ := by
      rw [geometric_shell_sum hx'.ne hab]
      unfold δ B
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- A purely scalar certificate for the positive sign of the empty-count
insertion. The width gap appears in the common geometric factor. -/
theorem emptyCount_insertion_bound {x z : ℝ} (hx : 0 < x) (hx' : x < 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i < 1)
    {a b j : ℕ} (hab : a ≤ b) (hja : j ≤ a) :
    (x^(a-j+1)*(1-x^(b-a))/(1-x)) *
      (1-x^j-z*x^j*((∏ i, (1-q i)⁻¹)-1)/(1-z*x^(a+1))) ≤
    axisLog x a (b-j) - axisLog x b (a-j) -
      ∑ h ∈ Ico (a+1) (b+1), positiveColorShell x z q h := by
  have hAxis := (axisLog_swap_bounds hx hx' hab hja).1
  rw [axisGapEnvelope_eq hx'.ne] at hAxis
  have hColor := positiveColorShell_sum_bound hx hx' hz hz' q hq hq' hab
  refine le_trans ?_ (sub_le_sub hAxis hColor)
  apply le_of_eq
  rw [show x^(a+1)=x^(a-j+1)*x^j by rw [← pow_add,show a-j+1+j=a+1 by omega]]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end
end Foulkes.FixedScale.Transition
