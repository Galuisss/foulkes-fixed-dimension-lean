import Foulkes.Transition.PressureShell
import Mathlib.Analysis.Convex.Deriv

namespace Foulkes.FixedScale.Transition

open Finset Real Set
open scoped BigOperators
noncomputable section

private def axisNumerator (v : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  log (1-exp (v*((n:ℝ)-s+1)))

/-- Real interpolation of the logarithm of the Gaussian binomial with
width (d) and remaining count (n-s). -/
def axisLogReal (v : ℝ) (d n : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ range d, (axisNumerator v (n+i) s-axisNumerator v i 0)

theorem axisLogReal_nat (v : ℝ) (d n j : ℕ) (hj : j ≤ n) :
    axisLogReal v d n j = axisLog (exp v) d (n-j) := by
  unfold axisLogReal axisLog
  apply sum_congr rfl
  intro i _
  simp only [axisNumerator,← exp_nat_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hj,sub_zero]
  congr 4 <;> ring

/-- Cancellation of the common factors persists for real count. -/
theorem axisLogReal_swap (v : ℝ) {a b : ℕ} (hab : a ≤ b) (s : ℝ) :
    axisLogReal v a b s-axisLogReal v b a s =
      ∑ i ∈ range (b-a), (axisNumerator v (a+i) 0-axisNumerator v (a+i) s) := by
  have h (t : ℝ) : (∑ i ∈ range b, axisNumerator v i t) =
      (∑ i ∈ range a, axisNumerator v i t) +
        ∑ i ∈ range (b-a), axisNumerator v (a+i) t := by
    conv_lhs => rw [← Nat.add_sub_of_le hab,sum_range_add]
  have hcommon : (∑ i ∈ range b, axisNumerator v i s) +
      (∑ i ∈ range a, axisNumerator v (b+i) s) =
      (∑ i ∈ range a, axisNumerator v i s) +
      (∑ i ∈ range b, axisNumerator v (a+i) s) := by
    rw [← sum_range_add,← sum_range_add,Nat.add_comm a b]
  simp only [axisLogReal,sum_sub_distrib]
  linarith only [h 0,h s,hcommon]

/-- The exact count derivative is a sum of geometric means from
the numerators of the Gaussian binomial. -/
def axisCountDeriv (v : ℝ) (d n : ℕ) (s : ℝ) : ℝ :=
  v * ∑ i ∈ range d, binaryDensity (v*((n:ℝ)+i-s+1))

theorem axisLogReal_hasDerivAt {v : ℝ} (hv : v < 0) (d n : ℕ) {s : ℝ}
    (hs : s < (n:ℝ)+1) :
    HasDerivAt (axisLogReal v d n) (axisCountDeriv v d n s) s := by
  rw [axisCountDeriv,mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  have hpos : 0 < (n:ℝ)+i-s+1 := by linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hparameter : HasDerivAt (fun t : ℝ => v*((n:ℝ)+i-t+1)) (-v) s := by
    simpa using ((((hasDerivAt_const s ((n:ℝ)+i)).sub (hasDerivAt_id s)).add_const 1).const_mul v)
  have h := (hasDerivAt_binaryPotential (mul_neg_of_neg_of_pos hv hpos)).comp s hparameter
  have h' := (h.neg.sub_const (axisNumerator v i 0))
  simpa [Function.comp_def,binaryPotential,axisNumerator,Nat.cast_add,mul_comm] using h'

theorem axisCountDeriv_antitoneOn {v : ℝ} (hv : v < 0) (d n : ℕ) :
    AntitoneOn (axisCountDeriv v d n) (Iio ((n:ℝ)+1)) := by
  intro y hy z hz hyz
  apply mul_le_mul_of_nonpos_left _ hv.le
  apply sum_le_sum
  intro i _
  have hz' : 0 < (n:ℝ)+i-z+1 := by
    have hz'' := mem_Iio.mp hz
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hy' : 0 < (n:ℝ)+i-y+1 := by linarith
  exact Color.density_le (mul_le_mul_of_nonpos_left (by linarith) hv.le)
    (mul_neg_of_neg_of_pos hv hz')

theorem axisLogReal_concaveOn {v : ℝ} (hv : v < 0) (d n : ℕ) :
    ConcaveOn ℝ (Iio ((n:ℝ)+1)) (axisLogReal v d n) := by
  have h (s : ℝ) (hs : s ∈ Iio ((n:ℝ)+1)) := axisLogReal_hasDerivAt hv d n (mem_Iio.mp hs)
  refine AntitoneOn.concaveOn_of_deriv (convex_Iio _) (fun s hs => (h s hs).continuousAt.continuousWithinAt)
    ?_ ?_
  · intro s hs
    exact (h s (interior_subset hs)).differentiableAt.differentiableWithinAt
  · intro s hs t ht hst
    rw [(h s (interior_subset hs)).deriv,(h t (interior_subset ht)).deriv]
    exact axisCountDeriv_antitoneOn hv d n (interior_subset hs) (interior_subset ht) hst

/-- The count tilt at a real center bounds the Gaussian-binomial
contribution at every retained count. -/
theorem axisLogReal_tilt_le {v : ℝ} (hv : v < 0) (d n : ℕ) {s j : ℝ}
    (hs : s < (n:ℝ)+1) (hj : j < (n:ℝ)+1) :
    axisLogReal v d n j-j*axisCountDeriv v d n s ≤
      axisLogReal v d n s-s*axisCountDeriv v d n s := by
  have hc := axisLogReal_concaveOn hv d n
  have hd := axisLogReal_hasDerivAt hv d n hs
  rcases lt_trichotomy s j with hsj | rfl | hjs
  · have h := hc.slope_le_of_hasDerivAt (mem_Iio.mpr hs) (mem_Iio.mpr hj) hsj hd
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr hsj)] at h
    linarith only [h]
  · exact le_rfl
  · have h := hc.le_slope_of_hasDerivAt (mem_Iio.mpr hj) (mem_Iio.mpr hs) hjs hd
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hjs)] at h
    linarith only [h]

/-- The first logarithmic term in the zero-color change at real count. -/
def axisGapEnvelopeReal (v : ℝ) (a b : ℕ) (s : ℝ) : ℝ :=
  exp (v*((a:ℝ)-s+1))*(1-exp (v*s))*(1-exp v^(b-a))/(1-exp v)

theorem axisGapEnvelopeReal_eq_sum {v : ℝ} (hv : v < 0) (a b : ℕ) (s : ℝ) :
    axisGapEnvelopeReal v a b s =
      ∑ i ∈ range (b-a), exp (v*((a:ℝ)+i-s+1))*(1-exp (v*s)) := by
  unfold axisGapEnvelopeReal
  have hx : exp v ≠ 1 := (exp_lt_one_iff.mpr hv).ne
  calc
    _ = (exp (v*((a:ℝ)-s+1))*(1-exp (v*s))) * ∑ i ∈ range (b-a), exp v^i := by
      rw [geom_sum_eq hx]
      field_simp
      ring
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← exp_nat_mul, mul_right_comm, ← exp_add]
      congr 2
      ring

/-- Error bounds for the first term of the logarithmic expansion, valid
all the way through the continuous count interpolation. -/
theorem axisLogReal_swap_bounds {v : ℝ} (hv : v < 0) {a b : ℕ} (hab : a ≤ b)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (a:ℝ)+1) :
    axisGapEnvelopeReal v a b s ≤ axisLogReal v a b s-axisLogReal v b a s ∧
    axisLogReal v a b s-axisLogReal v b a s ≤
      axisGapEnvelopeReal v a b s/(1-exp (v*((a:ℝ)-s+1))) := by
  rw [axisLogReal_swap v hab s,axisGapEnvelopeReal_eq_sum hv, sum_div]
  have hcmp (i : ℕ) :
      exp (v*((a:ℝ)+i+1)) ≤ exp (v*((a:ℝ)+i-s+1)) ∧
      exp (v*((a:ℝ)+i-s+1)) ≤ exp (v*((a:ℝ)-s+1)) :=
    ⟨exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) hv.le),
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith [Nat.cast_nonneg (α:=ℝ) i]) hv.le)⟩
  have hd (i : ℕ) : exp (v*((a:ℝ)+i-s+1))*(1-exp (v*s)) =
      exp (v*((a:ℝ)+i-s+1))-exp (v*((a:ℝ)+i+1)) := by
    rw [mul_sub,mul_one,← exp_add]
    congr 2
    ring
  have hu := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hv (by linarith : 0 < (a:ℝ)-s+1))
  constructor
  · apply sum_le_sum
    intro i _
    obtain ⟨hl,hh⟩ := hcmp i
    have h := log_one_sub_difference hl (hh.trans_lt hu)
    rw [hd]
    simp only [axisNumerator,Nat.cast_add,sub_zero]
    apply le_trans _ h.1
    apply (le_div_iff₀ (sub_pos.mpr (hl.trans_lt (hh.trans_lt hu)))).mpr
    exact mul_le_of_le_one_right (sub_nonneg.mpr hl) (by linarith [exp_pos (v*((a:ℝ)+i+1))])
  · apply sum_le_sum
    intro i _
    obtain ⟨hl,hh⟩ := hcmp i
    have h := log_one_sub_difference hl (hh.trans_lt hu)
    rw [hd]
    simp only [axisNumerator,Nat.cast_add,sub_zero]
    exact h.2.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hl) (sub_pos.mpr hu) (sub_le_sub_left hh _))

/-- The positive-color pressure gain is bounded by the zero-color gap
times a scalar comparison at the real count center. -/
theorem emptyCount_insertion_real_bound {ι : Type*} [Fintype ι] {v z : ℝ}
    (hv : v < 0) (hz : 0 ≤ z) (hz' : z ≤ 1) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hq' : ∀ i, q i < 1)
    {a b : ℕ} (hab : a ≤ b) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < (a:ℝ)+1) :
    (exp (v*((a:ℝ)-s+1))*(1-exp v^(b-a))/(1-exp v)) *
      (1-exp (v*s)-z*exp (v*s)*((∏ i, (1-q i)⁻¹)-1)/(1-z*exp v^(a+1))) ≤
    axisLogReal v a b s-axisLogReal v b a s -
      ∑ h ∈ Ico (a+1) (b+1), positiveColorShell (exp v) z q h := by
  have hx := exp_lt_one_iff.mpr hv
  refine le_trans ?_ (sub_le_sub (axisLogReal_swap_bounds hv hab hs0 hs).1
    (positiveColorShell_sum_bound (exp_pos v) hx hz hz' q hq hq' hab))
  apply le_of_eq
  simp only [axisGapEnvelopeReal,div_eq_mul_inv,mul_inv_rev]
  have hpow : exp v^(a+1) = exp (v*((a:ℝ)-s+1))*exp (v*s) := by
    rw [← exp_nat_mul, ← exp_add,Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  conv_lhs => rw [hpow]
  conv_rhs => rw [hpow]
  ring

end
end Foulkes.FixedScale.Transition
