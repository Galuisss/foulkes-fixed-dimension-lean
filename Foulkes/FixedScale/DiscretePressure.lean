import Foulkes.FixedScale.Marking
import Foulkes.FixedScale.Pressure
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Foulkes.FixedScale

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def discretePressure (y : ι → ℝ) (d : ℕ) (t : ℝ) : ℝ :=
  ∑ s : Sym ι d, -Real.log (1 - t * multisetWeight y s)

theorem discretePressure_eq_log_product {y : ι → ℝ} {d : ℕ} {t : ℝ}
    (hy : ∀ s : Sym ι d, t * multisetWeight y s < 1) :
    discretePressure y d t = Real.log (∏ s : Sym ι d, (1 - t * multisetWeight y s)⁻¹) := by
  rw [Real.log_prod (fun s _ ↦ inv_ne_zero (sub_pos.mpr (hy s)).ne')]
  simp [discretePressure, Real.log_inv]

omit [Fintype ι] [DecidableEq ι] in
private theorem multisetWeight_pow (y : ι → ℝ) {d : ℕ} (s : Sym ι d) (p : ℕ) :
    multisetWeight y s ^ p = multisetWeight (fun a ↦ y a ^ p) s := by
  unfold multisetWeight
  generalize s.val = m
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [mul_pow, ih]

theorem hasSum_discretePressure {y : ι → ℝ} {d : ℕ} {t : ℝ}
    (hy : ∀ s : Sym ι d, |t * multisetWeight y s| < 1) :
    HasSum (fun j : ℕ ↦ t ^ (j + 1) *
      completeValue (fun a ↦ y a ^ (j + 1)) d / ((j : ℝ) + 1)) (discretePressure y d t) := by
  have h := hasSum_sum (s := Finset.univ)
    (fun (s : Sym ι d) _ ↦ Real.hasSum_pow_div_log_of_abs_lt_one (hy s))
  convert h using 1
  · ext j
    unfold completeValue
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, multisetWeight_pow]
  · rfl

/-- For comparable degrees, the discrete saddle pressures differ by a
quantity controlled linearly in the degree increment. -/
theorem discretePressure_difference_bound {y : ι → ℝ} {a b : ℕ} {t H B K : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (ht : 0 ≤ t) (hH : 0 ≤ H) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hy : ∀ i, 0 ≤ y i) (hlargest : ∃ i, 1 ≤ y i)
    (hyB : ∀ i, y i ≤ Real.exp (B / a))
    (hda : ∀ s : Sym ι a, |t * multisetWeight y s| < 1)
    (hdb : ∀ s : Sym ι b, |t * multisetWeight y s| < 1)
    (hsize : ∀ j : ℕ, completeValue (fun i ↦ y i ^ (j + 1)) a ≤ H * K ^ (j + 1))
    (hq : t * K * Real.exp ((B + Fintype.card ι) * ((b : ℝ) - a) / a) ≤ 1 / 2) :
    let u := (B + Fintype.card ι) * ((b : ℝ) - a) / a
    0 ≤ discretePressure y b t - discretePressure y a t ∧
      discretePressure y b t - discretePressure y a t ≤ 2 * H * u * (t * K * Real.exp u) := by
  let u := (B + Fintype.card ι) * ((b : ℝ) - a) / a
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hgap : 0 ≤ (b : ℝ) - a := sub_nonneg.mpr (by exact_mod_cast hab)
  have hu : 0 ≤ u := div_nonneg (mul_nonneg (add_nonneg hB (Nat.cast_nonneg _)) hgap) ha'.le
  let c (j : ℕ) := completeValue (fun i ↦ y i ^ (j + 1)) a
  let C (j : ℕ) := completeValue (fun i ↦ y i ^ (j + 1)) b
  have hc (j : ℕ) : 0 ≤ c j := completeValue_nonneg (fun i ↦ pow_nonneg (hy i) _) _
  obtain ⟨i, hi⟩ := hlargest
  have hmono (j : ℕ) : c j ≤ C j :=
    completeValue_mono_of_one_le (fun i ↦ pow_nonneg (hy i) _) i (one_le_pow₀ hi) hab
  have hC (j : ℕ) : C j ≤ Real.exp (((j : ℝ) + 1) * u) * c j := by
    have hbound (i : ι) : y i ^ (j + 1) ≤ Real.exp (((j : ℝ) + 1) * (B / a)) := by
      rw [← Nat.cast_succ, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (hy i) (hyB i) _
    have hstep := completeValue_le_exp_steps (fun i ↦ pow_nonneg (hy i) _) hbound a (b - a)
    rw [Nat.add_sub_of_le hab, Nat.cast_sub hab] at hstep
    refine hstep.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hc j))
    have hcard : (Fintype.card ι : ℝ) / ((a : ℝ) + 1) ≤ (Fintype.card ι : ℝ) / a :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) ha' (by linarith)
    have hj : 1 ≤ (j : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
    have hcard' : (Fintype.card ι : ℝ) / ((a : ℝ) + 1) ≤
        ((j : ℝ) + 1) * ((Fintype.card ι : ℝ) / a) :=
      hcard.trans (le_mul_of_one_le_left (by positivity) hj)
    have hadd := add_le_add_left hcard' (((j : ℝ) + 1) * (B / a))
    have hmul := mul_le_mul_of_nonneg_right hadd hgap
    calc
      _ = ((Fintype.card ι : ℝ) / ((a : ℝ) + 1) + ((j : ℝ) + 1) * (B / a)) * ((b : ℝ) - a) := by ring
      _ ≤ _ := hmul
      _ = _ := by dsimp [u]; ring
  have hsum := hasSum_discretePressure hdb |>.sub (hasSum_discretePressure hda)
  let f (j : ℕ) : ℝ := t ^ (j + 1) * C j / ((j : ℝ) + 1) -
    t ^ (j + 1) * c j / ((j : ℝ) + 1)
  have hsf : HasSum f (discretePressure y b t - discretePressure y a t) := hsum
  have hf₀ (j : ℕ) : 0 ≤ f j :=
    sub_nonneg.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hmono j) (pow_nonneg ht _)) (by positivity))
  obtain ⟨hupper, -, hsum_upper⟩ := pressure_increment_bound hc hsize hH hK ht hu hq
  change 0 ≤ discretePressure y b t - discretePressure y a t ∧
    discretePressure y b t - discretePressure y a t ≤ 2 * H * u * (t * K * Real.exp u)
  rw [← hsf.tsum_eq]
  refine ⟨tsum_nonneg hf₀, (hsf.summable.tsum_le_tsum (fun j ↦ ?_) hupper).trans hsum_upper⟩
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  unfold f
  calc
    _ ≤ t ^ (j + 1) * (Real.exp (((j : ℝ) + 1) * u) * c j) / ((j : ℝ) + 1) -
        t ^ (j + 1) * c j / ((j : ℝ) + 1) :=
      sub_le_sub_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hC j) (pow_nonneg ht _)) hj.le) _
    _ = _ := by ring

end Foulkes.FixedScale
