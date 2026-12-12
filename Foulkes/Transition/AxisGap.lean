import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace Foulkes.FixedScale.Transition

open Finset
open scoped BigOperators

noncomputable section

/-- Bounds for one difference of logarithms in a zero-color product. -/
theorem log_one_sub_difference {v u : ℝ} (hvu : v ≤ u) (hu : u < 1) :
    (u-v)/(1-v) ≤ Real.log (1-v)-Real.log (1-u) ∧
    Real.log (1-v)-Real.log (1-u) ≤ (u-v)/(1-u) := by
  have hv' : 0 < 1-v := by linarith
  have hu' : 0 < 1-u := by linarith
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hu' hv')
    rw [Real.log_div hu'.ne' hv'.ne'] at h
    have he : (1-u)/(1-v)-1 = -(u-v)/(1-v) := by
      field_simp
      ring
    rw [he,neg_div] at h
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hv' hu')
    rw [Real.log_div hv'.ne' hu'.ne'] at h
    have he : (1-v)/(1-u)-1 = (u-v)/(1-u) := by
      field_simp
      ring
    exact h.trans_eq he

/-- Logarithm of the zero-color Gaussian binomial at a real ratio. -/
def axisLog (q : ℝ) (d n : ℕ) : ℝ :=
  ∑ i ∈ range d, (Real.log (1-q^(n+i+1)) - Real.log (1-q^(i+1)))

private def axisPrefix (q : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, Real.log (1-q^(i+1))

private theorem axisLog_eq_axisPrefix (q : ℝ) (d n : ℕ) :
    axisLog q d n = axisPrefix q (n+d) - axisPrefix q n - axisPrefix q d := by
  unfold axisLog axisPrefix
  rw [sum_sub_distrib,sum_range_add]
  ring

/-- The factors common to the two zero-color Gaussian binomials cancel. -/
theorem axisLog_swap (q : ℝ) {a b j : ℕ} (hab : a ≤ b) (hja : j ≤ a) :
    axisLog q a (b-j) - axisLog q b (a-j) =
      ∑ i ∈ range (b-a),
        (Real.log (1-q^(a+i+1)) - Real.log (1-q^(a-j+i+1))) := by
  simp only [axisLog_eq_axisPrefix]
  rw [show b-j+a = a-j+b by omega]
  have hb : axisPrefix q b = axisPrefix q a + ∑ i ∈ range (b-a), Real.log (1-q^(a+i+1)) := by
    unfold axisPrefix
    conv_lhs => rw [← Nat.add_sub_of_le hab, sum_range_add]
  have hb' : axisPrefix q (b-j) = axisPrefix q (a-j) +
      ∑ i ∈ range (b-a), Real.log (1-q^(a-j+i+1)) := by
    unfold axisPrefix
    conv_lhs => rw [show b-j=(a-j)+(b-a) by omega, sum_range_add]
  rw [hb,hb',sum_sub_distrib]
  ring

/-- The first logarithmic term in the zero-color change. -/
def axisGapEnvelope (q : ℝ) (a b j : ℕ) : ℝ :=
  ∑ i ∈ range (b-a), q^(a-j+i+1) * (1-q^j)

private theorem axisPowers_compare {q : ℝ} (hq : 0 < q) (hq' : q < 1) {a j i : ℕ}
    (hja : j ≤ a) :
    q^(a+i+1) ≤ q^(a-j+i+1) ∧ q^(a-j+i+1) < 1 := by
  refine ⟨?_,pow_lt_one₀ hq.le hq' (by omega)⟩
  exact pow_le_pow_of_le_one hq.le hq'.le (by omega)

/-- The zero-color change lies between its first term and that term
divided by the smallest denominator. -/
theorem axisLog_swap_bounds {q : ℝ} (hq : 0 < q) (hq' : q < 1) {a b j : ℕ}
    (hab : a ≤ b) (hja : j ≤ a) :
    axisGapEnvelope q a b j ≤ axisLog q a (b-j) - axisLog q b (a-j) ∧
    axisLog q a (b-j) - axisLog q b (a-j) ≤
      axisGapEnvelope q a b j / (1-q^(a-j+1)) := by
  rw [axisLog_swap q hab hja,axisGapEnvelope,Finset.sum_div]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    obtain ⟨hvu,hu⟩ := axisPowers_compare hq hq' (i:=i) hja
    have hv := pow_nonneg hq.le (a+i+1)
    have hd : q^(a-j+i+1)*(1-q^j) = q^(a-j+i+1)-q^(a+i+1) := by
      rw [mul_sub,mul_one,← pow_add,show a-j+i+1+j=a+i+1 by omega]
    rw [hd]
    apply le_trans _ (log_one_sub_difference hvu hu).1
    apply (le_div_iff₀ (by linarith : 0 < 1-q^(a+i+1))).mpr
    exact mul_le_of_le_one_right (sub_nonneg.mpr hvu) (by linarith)
  · apply Finset.sum_le_sum
    intro i _
    obtain ⟨hvu,hu⟩ := axisPowers_compare hq hq' (i:=i) hja
    have hd : q^(a-j+i+1)*(1-q^j) = q^(a-j+i+1)-q^(a+i+1) := by
      rw [mul_sub,mul_one,← pow_add,show a-j+i+1+j=a+i+1 by omega]
    rw [hd]
    apply (log_one_sub_difference hvu hu).2.trans
    apply div_le_div_of_nonneg_left (sub_nonneg.mpr hvu)
    · have h := pow_lt_one₀ hq.le hq' (by omega : a-j+1 ≠ 0)
      linarith
    · exact sub_le_sub_left (pow_le_pow_of_le_one hq.le hq'.le (by omega)) _

theorem axisGapEnvelope_eq {q : ℝ} (hq : q ≠ 1) (a b j : ℕ) :
    axisGapEnvelope q a b j =
      q^(a-j+1)*(1-q^j)*(1-q^(b-a))/(1-q) := by
  unfold axisGapEnvelope
  calc
    _ = q^(a-j+1)*(1-q^j) * ∑ i ∈ range (b-a), q^i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [show a-j+i+1=(a-j+1)+i by omega,pow_add]
      ring
    _ = _ := by
      rw [geom_sum_eq hq]
      field_simp
      ring

theorem axisLog_swap_pos {q : ℝ} (hq : 0 < q) (hq' : q < 1) {a b j : ℕ}
    (hab : a < b) (hj : 0 < j) (hja : j ≤ a) :
    0 < axisLog q a (b-j) - axisLog q b (a-j) := by
  refine lt_of_lt_of_le ?_ (axisLog_swap_bounds hq hq' hab.le hja).1
  rw [axisGapEnvelope_eq hq'.ne]
  have hj' : q^j < 1 := pow_lt_one₀ hq.le hq' hj.ne'
  have hb' : q^(b-a) < 1 := pow_lt_one₀ hq.le hq' (by omega)
  positivity

/-- The mean of a geometric variable with ratio zq^i. -/
def axisMean (q z : ℝ) (i : ℕ) : ℝ := z*q^i/(1-z*q^i)

/-- One rectangle on either side of the integral of the zero-color mean. -/
theorem axisMean_log_step {q z : ℝ} (hq : 0 < q) (hq' : q < 1) (hz : 0 ≤ z) (hz' : z < 1)
    (i : ℕ) :
    (-Real.log q)*axisMean q z (i+1) ≤
      Real.log (1-z*q^(i+1))-Real.log (1-z*q^i) ∧
      Real.log (1-z*q^(i+1))-Real.log (1-z*q^i) ≤
        (-Real.log q)*axisMean q z i := by
  let s := z*q^i
  have hs : 0 ≤ s := mul_nonneg hz (pow_nonneg hq.le _)
  have hs' : s < 1 := (mul_le_of_le_one_right hz (pow_le_one₀ hq.le hq'.le)).trans_lt hz'
  have hsq : s*q ≤ s := mul_le_of_le_one_right hs hq'.le
  have h0 := log_one_sub_difference hsq hs'
  have hlog_lo : 1-q ≤ -Real.log q := by
    linarith [Real.log_le_sub_one_of_pos hq]
  have hlog_hi : (-Real.log q)*q ≤ 1-q := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
    rw [Real.log_inv] at h
    simpa [sub_mul,inv_mul_cancel₀ hq.ne'] using (mul_le_mul_of_nonneg_right h hq.le)
  simp only [axisMean,pow_succ,← mul_assoc]
  change (-Real.log q)*(s*q/(1-s*q)) ≤ _ ∧ _ ≤ (-Real.log q)*(s/(1-s))
  refine ⟨?_ ,?_⟩
  · refine le_trans ?_ h0.1
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (by linarith)
    calc
      (-Real.log q)*(s*q) = ((-Real.log q)*q)*s := by ring
      _ ≤ (1-q)*s := mul_le_mul_of_nonneg_right hlog_hi hs
      _ = _ := by ring
  · refine h0.2.trans ?_
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (by linarith)
    calc
      s-s*q = (1-q)*s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hlog_lo hs

/-- The axis count is bounded by two integrated rectangle estimates.
The one-point offset gives the count-gap error used near z=1. -/
theorem axisMean_sum_log_bounds {q z : ℝ} (hq : 0 < q) (hq' : q < 1) (hz : 0 ≤ z) (hz' : z < 1)
    (d : ℕ) :
    (-Real.log q)*(∑ i ∈ range d, axisMean q z (i+1)) ≤
      Real.log (1-z*q^d)-Real.log (1-z) ∧
    Real.log (1-z*q^d)-Real.log (1-z) ≤
      (-Real.log q)*(∑ i ∈ range d, axisMean q z i) := by
  have ht : (∑ i ∈ range d, (Real.log (1-z*q^(i+1))-Real.log (1-z*q^i))) =
      Real.log (1-z*q^d)-Real.log (1-z) := by
    simpa using sum_range_sub (fun i : ℕ => Real.log (1-z*q^i)) d
  rw [← ht,mul_sum,mul_sum]
  exact ⟨sum_le_sum (fun i _ => (axisMean_log_step hq hq' hz hz' i).1),
    sum_le_sum (fun i _ => (axisMean_log_step hq hq' hz hz' i).2)⟩

end
end Foulkes.FixedScale.Transition
