import Foulkes.FixedScale.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Topology

namespace Foulkes.FixedScale

private theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

private theorem sq_nat_le_four_pow (n : ℕ) : (n : ℝ)^2 ≤ 4^n := by
  have hn : (n : ℝ) ≤ (2 : ℝ)^n := by
    exact_mod_cast (Nat.le_succ n).trans (succ_le_two_pow n)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2).trans_eq ?_
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

/-- The short-term cost is bounded by a constant times the tail ratio,
whether or not the tail size tends to infinity. -/
theorem binary_short_cost_bound {K loss : ℕ} {C x : ℝ}
    (hK : K ≤ 10 * loss) (hloss : 1 ≤ loss)
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hq : (max 1 (4 * C))^10 * x ≤ 1) :
    (K : ℝ)^2 * C^K * x^loss ≤ (max 1 (4 * C))^10 * x := by
  let D := max 1 (4 * C)
  have hD : 1 ≤ D := le_max_left _ _
  have hq₀ : 0 ≤ D^10 * x := by positivity
  calc
    _ ≤ (4 : ℝ)^K * C^K * x^loss := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sq_nat_le_four_pow K) (pow_nonneg hC _)) (pow_nonneg hx _)
    _ = (4 * C)^K * x^loss := by rw [mul_pow]
    _ ≤ D^K * x^loss := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (by norm_num) hC) (le_max_right _ _) _) (pow_nonneg hx _)
    _ ≤ D^(10 * loss) * x^loss := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hD hK) (pow_nonneg hx _)
    _ = (D^10 * x)^loss := by rw [mul_pow, pow_mul]
    _ ≤ (D^10 * x)^1 := pow_le_pow_of_le_one hq₀ hq hloss
    _ = _ := by rw [pow_one]

theorem binary_short_cost_tendsto_zero {K loss : ℕ → ℕ} {x : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hx₀ : ∀ᶠ n in atTop, 0 ≤ x n) (hx : Tendsto x atTop (𝓝 0))
    (hK : ∀ᶠ n in atTop, K n ≤ 10 * loss n ∧ 1 ≤ loss n) :
    Tendsto (fun n ↦ (K n : ℝ)^2 * C^(K n) * (x n)^(loss n)) atTop (𝓝 0) := by
  have hu : Tendsto (fun n ↦ (max 1 (4 * C))^10 * x n) atTop (𝓝 0) := by
    simpa using hx.const_mul ((max 1 (4 * C))^10)
  exact squeeze_zero'
    (hx₀.mono fun n hn ↦ by positivity)
    ((hx₀.and (hK.and ((tendsto_order.1 hu).2 1 zero_lt_one))).mono fun n hn ↦
      binary_short_cost_bound hn.2.1.1 hn.2.1.2 hC hn.1 hn.2.2.le) hu

/-- The long-term cost is dominated by a geometric series retaining the
first power of the tail ratio. -/
theorem binary_long_cost_bound {t : ℝ} (ht : 0 ≤ t) (ht₁ : 4 * t ≤ 1 / 2) :
    0 ≤ (∑' j : ℕ, ((j : ℝ) + 2)^2 * t^(j + 1)) ∧
      (∑' j : ℕ, ((j : ℝ) + 2)^2 * t^(j + 1)) ≤ 8 * t := by
  let q := 4 * t
  have hq₀ : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q < 1 := ht₁.trans_lt (by norm_num)
  have hgeom := summable_geometric_of_lt_one hq₀ hq₁
  have hg : Summable (fun j : ℕ ↦ q * q^j) := hgeom.mul_left _
  have hcompare (j : ℕ) : ((j : ℝ) + 2)^2 * t^(j + 1) ≤ q * q^j := by
    have hj : (j : ℝ) + 2 ≤ (2 : ℝ)^(j + 1) := by
      exact_mod_cast succ_le_two_pow (j + 1)
    have hp : ((j : ℝ) + 2)^2 ≤ (4 : ℝ)^(j + 1) := by
      refine (pow_le_pow_left₀ (by positivity) hj 2).trans_eq ?_
      rw [← pow_mul, mul_comm (j + 1) 2, pow_mul]
      norm_num
    calc
      _ ≤ (4 : ℝ)^(j + 1) * t^(j + 1) :=
        mul_le_mul_of_nonneg_right hp (pow_nonneg ht _)
      _ = _ := by rw [← mul_pow, ← show q = 4 * t from rfl, pow_succ']
  have hf₀ (j : ℕ) : 0 ≤ ((j : ℝ) + 2)^2 * t^(j + 1) := by positivity
  have hf := hg.of_nonneg_of_le hf₀ hcompare
  refine ⟨tsum_nonneg hf₀, (hf.tsum_le_tsum hcompare hg).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁]
  have hinv : (1 - q)⁻¹ ≤ (2 : ℝ) := by
    rw [← one_div, div_le_iff₀ (sub_pos.mpr hq₁)]
    change q ≤ 1 / 2 at ht₁
    linarith
  exact (mul_le_mul_of_nonneg_left hinv hq₀).trans_eq (by dsimp [q]; ring)

theorem binary_long_cost_tendsto_zero {t : ℕ → ℝ}
    (ht₀ : ∀ᶠ n in atTop, 0 ≤ t n) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑' j : ℕ, ((j : ℝ) + 2)^2 * (t n)^(j + 1)) atTop (𝓝 0) := by
  have h₄ : Tendsto (fun n ↦ 4 * t n) atTop (𝓝 0) := by simpa using ht.const_mul (4 : ℝ)
  have hb := ht₀.and ((tendsto_order.1 h₄).2 (1/2) (by norm_num))
  exact squeeze_zero'
    (hb.mono fun _ hn ↦ (binary_long_cost_bound hn.1 hn.2.le).1)
    (hb.mono fun _ hn ↦ (binary_long_cost_bound hn.1 hn.2.le).2)
    (by simpa using ht.const_mul (8 : ℝ))

/-- Once the two classes of error are bounded relative to the positive
principal sum, the signed total is positive on the original sequence. -/
theorem binary_difference_eventually_pos {P L S Q F eL eS : ℕ → ℝ}
    (hP : ∀ᶠ n in atTop, 0 < P n)
    (hL : ∀ᶠ n in atTop, |L n| ≤ eL n * P n)
    (hS : ∀ᶠ n in atTop, |S n| ≤ eS n * P n)
    (h₁ : Tendsto eL atTop (𝓝 0)) (h₂ : Tendsto eS atTop (𝓝 0))
    (heq : ∀ᶠ n in atTop, Q n - F n = P n + L n + S n) :
    ∀ᶠ n in atTop, F n < Q n := by
  have h := (tendsto_order.1 (show Tendsto (fun n ↦ eL n + eS n) atTop (𝓝 0) by
    simpa using h₁.add h₂)).2 1 zero_lt_one
  filter_upwards [hP, hL, hS, heq, h] with n hp hl hs hq hn
  have hsub := mul_lt_mul_of_pos_right hn hp
  linarith only [hsub, (abs_le.1 hl).1, (abs_le.1 hs).1, hq]


theorem Configuration.gap_le_tail {r : ℕ} (x : Configuration r) (hn : x.Normal) :
    (x.b : ℝ) - x.a ≤ x.tail := by
  rw [← Nat.cast_sub x.a_le_b]
  exact_mod_cast hn.2.2.2

theorem Configuration.binary_b_le_twice {r : ℕ} (x : Configuration r) (hn : x.Normal)
    (hsmall : (x.tail : ℝ) ≤ Real.sqrt x.m) :
    (x.b : ℝ) ≤ 2 * x.a := by
  by_contra! hb
  have hgap : (0 : ℝ) < (x.b : ℝ) - x.a := by linarith [x.a_pos]
  have hsq : ((x.b : ℝ) - x.a)^2 ≤ x.m :=
    (pow_le_pow_left₀ hgap.le ((x.gap_le_tail hn).trans hsmall) 2).trans_eq (Real.sq_sqrt (by positivity))
  have h₁ := mul_lt_mul_of_pos_right (show (x.a : ℝ) < (x.b : ℝ) - x.a by linarith) hgap
  have h₂ := mul_lt_mul_of_pos_left (show (x.b : ℝ) < 2 * ((x.b : ℝ) - x.a) by linarith) x.a_pos
  nlinarith only [hsq, h₁, h₂, x.two_m_le]

theorem binary_degree_ratio_tendsto_one {r : ℕ} {s : CaseSequence r} (hn : ∀ n, (s n).Normal)
    (htail : Tendsto (fun n ↦ ((s n).tail : ℝ) / Real.sqrt (s n).m) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((s n).b : ℝ) / (s n).a) atTop (𝓝 1) := by
  have hsqrt (n : ℕ) : 0 < Real.sqrt (s n).m :=
    Real.sqrt_pos.2 ((s n).normal_m_pos (hn n))
  have hsmall : ∀ᶠ n in atTop, ((s n).tail : ℝ) ≤ Real.sqrt (s n).m :=
    ((tendsto_order.1 htail).2 1 zero_lt_one).mono fun n h ↦
      ((div_le_iff₀ (hsqrt n)).1 h.le).trans_eq (one_mul _)
  have hzero : Tendsto (fun n ↦ (((s n).b : ℝ) - (s n).a) / (s n).a) atTop (𝓝 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun n ↦ div_nonneg (sub_nonneg.mpr (by exact_mod_cast (s n).a_le_b))
        (s n).a_pos.le) ?_ htail
    filter_upwards [hsmall] with n hh
    have hb := (s n).binary_b_le_twice (hn n) hh
    have hm : Real.sqrt (s n).m ≤ (s n).a := by
      apply (Real.sqrt_le_left (s n).a_pos.le).2
      nlinarith only [mul_le_mul_of_nonneg_left hb (s n).a_pos.le, (s n).two_m_le]
    exact (div_le_div_of_nonneg_right ((s n).gap_le_tail (hn n)) (s n).a_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) (hsqrt n) hm)
  have hc : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have ht := hc.add hzero
  rw [add_zero] at ht
  convert ht using 1
  ext n
  rw [sub_div, div_self (s n).a_pos.ne']
  ring

theorem Configuration.a_le_sqrt_mul_log {r : ℕ} (x : Configuration r) {c : ℝ}
    (hc : 0 < c) (hm : c * ((x.a : ℝ) / Real.log x.a)^2 ≤ x.m) :
    (x.a : ℝ) ≤ (1 / Real.sqrt c) * Real.sqrt x.m * Real.log x.a := by
  have h := Real.sqrt_le_sqrt hm
  rw [Real.sqrt_mul hc.le, Real.sqrt_sq (div_nonneg x.a_pos.le x.log_a_pos.le)] at h
  have h' := (div_le_iff₀ x.log_a_pos).1 (show Real.sqrt c * (x.a : ℝ) / Real.log x.a ≤ Real.sqrt x.m by
    rw [mul_div_assoc]
    exact h)
  have h'' := (le_div_iff₀ (Real.sqrt_pos.2 hc)).2 (show (x.a : ℝ) * Real.sqrt c ≤ Real.sqrt x.m * Real.log x.a by
    simpa only [mul_comm] using h')
  exact h''.trans_eq (by ring)

/-- Group the long errors by their principal parent and compare all short
errors to one positive principal term. -/
theorem binary_grouped_difference_eventually_pos {ι κ υ : Type*}
    {main : ℕ → Finset ι} {long : ℕ → ι → Finset κ} {short : ℕ → Finset υ}
    {P : ℕ → ι → ℝ} {L : ℕ → ι → κ → ℝ} {S : ℕ → υ → ℝ}
    {base : ℕ → ι} {F Q eL eS : ℕ → ℝ}
    (hmain : ∀ᶠ n in atTop, base n ∈ main n ∧ 0 < P n (base n) ∧ ∀ i ∈ main n, 0 ≤ P n i)
    (hlong : ∀ᶠ n in atTop, ∀ i ∈ main n, (∑ j ∈ long n i, |L n i j|) ≤ eL n * P n i)
    (hshort : ∀ᶠ n in atTop, 0 ≤ eS n ∧ (∑ j ∈ short n, |S n j|) ≤ eS n * P n (base n))
    (h₁ : Tendsto eL atTop (𝓝 0)) (h₂ : Tendsto eS atTop (𝓝 0))
    (heq : ∀ᶠ n in atTop, Q n - F n =
      (∑ i ∈ main n, P n i) + (∑ i ∈ main n, ∑ j ∈ long n i, L n i j) + ∑ j ∈ short n, S n j) :
    ∀ᶠ n in atTop, F n < Q n := by
  have hP : ∀ᶠ n in atTop, 0 < ∑ i ∈ main n, P n i :=
    hmain.mono fun n hn ↦ hn.2.1.trans_le (Finset.single_le_sum hn.2.2 hn.1)
  have hL : ∀ᶠ n in atTop, |∑ i ∈ main n, ∑ j ∈ long n i, L n i j| ≤
      eL n * ∑ i ∈ main n, P n i := by
    filter_upwards [hlong] with n hn
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ (Finset.abs_sum_le_sum_abs _ _).trans (hn i hi)
  have hS : ∀ᶠ n in atTop, |∑ j ∈ short n, S n j| ≤ eS n * ∑ i ∈ main n, P n i := by
    filter_upwards [hshort, hmain] with n hs hm
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hs.2.trans
      (mul_le_mul_of_nonneg_left (Finset.single_le_sum hm.2.2 hm.1) hs.1))
  exact binary_difference_eventually_pos hP hL hS h₁ h₂ heq

end Foulkes.FixedScale
