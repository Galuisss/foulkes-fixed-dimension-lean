import Foulkes.FixedScale.ThetaPressure
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.BigOperators.Intervals

open Set

namespace Foulkes.FixedScale

/-- This normalization has value x at zero and gives the same ratios as the
hyperbolic-sine factors at a nonzero tilt. -/
noncomputable def binaryQuantum (θ x : ℝ) : ℝ :=
  Real.exp (θ * x / 2) * thetaShape θ x

theorem binaryQuantum_pos {θ x : ℝ} (hx : 0 < x) : 0 < binaryQuantum θ x :=
  mul_pos (Real.exp_pos _) (thetaShape_pos hx)

@[simp]
theorem binaryQuantum_zero (x : ℝ) : binaryQuantum 0 x = x := by
  simp [binaryQuantum, thetaShape]

theorem binaryQuantum_eq_sinh {θ : ℝ} (hθ : θ ≠ 0) (x : ℝ) :
    binaryQuantum θ x = 2 * Real.sinh (θ * x / 2) / θ := by
  rw [binaryQuantum, thetaShape, ite_eq_right hθ, Real.sinh_eq]
  have he : Real.exp (θ * x / 2) * Real.exp (-θ * x) = Real.exp (-(θ * x / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [← mul_div_assoc]
  rw [mul_sub, mul_one, he]
  ring

theorem log_binaryQuantum {θ x : ℝ} (hx : 0 < x) :
    Real.log (binaryQuantum θ x) = θ * x / 2 + thetaLog θ x := by
  rw [binaryQuantum, Real.log_mul (Real.exp_ne_zero _) (thetaShape_pos hx).ne', Real.log_exp]
  rfl

noncomputable def binaryShiftLog (θ a b t : ℝ) : ℝ :=
  θ * (b - a) / 2 + thetaLog θ (b + t) - thetaLog θ (a + t)

theorem binaryShiftLog_eq_log_ratio {θ a b t : ℝ} (hab : a ≤ b) (ht : -a < t) :
    binaryShiftLog θ a b t =
      Real.log (binaryQuantum θ (b + t) / binaryQuantum θ (a + t)) := by
  have ha : 0 < a + t := by linarith
  have hb : 0 < b + t := by linarith
  rw [Real.log_div (binaryQuantum_pos hb).ne' (binaryQuantum_pos ha).ne',
    log_binaryQuantum hb, log_binaryQuantum ha, binaryShiftLog]
  ring

theorem thetaLogDeriv_strictAnti (θ : ℝ) : StrictAntiOn (thetaLogDeriv θ) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
  · exact continuousOn_of_forall_continuousAt fun x hx ↦ (hasDerivAt_thetaLogDeriv θ hx).continuousAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_thetaLogDeriv θ hx).deriv]
    exact (thetaLogSecond_le (θ := θ) hx le_rfl (mul_nonneg (abs_nonneg θ) hx.le) le_rfl).trans_lt
      (neg_neg_of_pos (div_pos (Real.exp_pos _) (pow_pos hx 2)))

private theorem hasDerivAt_binaryShiftLog {θ a b t : ℝ} (hab : a ≤ b) (ht : -a < t) :
    HasDerivAt (binaryShiftLog θ a b)
      (thetaLogDeriv θ (b + t) - thetaLogDeriv θ (a + t)) t := by
  have ha := (hasDerivAt_thetaLog θ (show 0 < a + t by linarith)).comp_const_add a t
  have hb := (hasDerivAt_thetaLog θ (show 0 < b + t by linarith)).comp_const_add b t
  exact (hb.const_add _).sub ha

/-- The shift ratio is strictly decreasing in the shift, including at zero
tilt. -/
theorem binaryShiftLog_strictAnti {θ a b : ℝ} (hab : a < b) :
    StrictAntiOn (binaryShiftLog θ a b) (Ioi (-a)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi (-a))
  · exact continuousOn_of_forall_continuousAt fun t ht ↦
      (hasDerivAt_binaryShiftLog hab.le ht).continuousAt
  · intro t ht
    rw [interior_Ioi] at ht
    change -a < t at ht
    rw [(hasDerivAt_binaryShiftLog hab.le ht).deriv]
    exact sub_neg.mpr (thetaLogDeriv_strictAnti θ
      (show 0 < a + t by linarith) (show 0 < b + t by linarith) (by linarith))

theorem matched_log_difference_nonneg {ι : Type*} [Fintype ι]
    {θ a b : ℝ} (hab : a < b) {t cell : ι → ℝ}
    (ht : ∀ i, t i < a) (hmatch : ∀ i, cell i ≤ t i) :
    0 ≤ ∑ i, (binaryShiftLog θ a b (-t i) - binaryShiftLog θ a b (-cell i)) := by
  refine Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr ?_
  exact (binaryShiftLog_strictAnti hab).antitoneOn
    (show -a < -t i by linarith [ht i])
    (show -a < -cell i by linarith [ht i, hmatch i])
    (neg_le_neg (hmatch i))

theorem matched_log_difference_pos {ι : Type*} [Fintype ι]
    {θ a b : ℝ} (hab : a < b) {t cell : ι → ℝ}
    (ht : ∀ i, t i < a) (hmatch : ∀ i, cell i ≤ t i) (hJ : 0 < ∑ i, (t i - cell i)) :
    0 < ∑ i, (binaryShiftLog θ a b (-t i) - binaryShiftLog θ a b (-cell i)) := by
  classical
  have hstrict : ∃ i, cell i < t i := by
    by_contra! hn
    have he (i : ι) : t i = cell i := le_antisymm (hn i) (hmatch i)
    simp [he] at hJ
  obtain ⟨i, hi⟩ := hstrict
  refine Finset.sum_pos' (fun j _ ↦ sub_nonneg.mpr ?_) ⟨i, Finset.mem_univ _, sub_pos.mpr ?_⟩
  · exact (binaryShiftLog_strictAnti hab).antitoneOn
      (show -a < -t j by linarith [ht j])
      (show -a < -cell j by linarith [ht j, hmatch j]) (neg_le_neg (hmatch j))
  · exact (binaryShiftLog_strictAnti hab)
      (show -a < -t i by linarith [ht i])
      (show -a < -cell i by linarith [ht i, hmatch i]) (neg_lt_neg hi)

theorem matched_product_strict {ι : Type*} [Fintype ι] {F Q θ a b : ℝ}
    (hF : 0 < F) (hQ : 0 < Q) (hab : a < b)
    {t cell : ι → ℝ} (ht : ∀ i, t i < a) (hmatch : ∀ i, cell i ≤ t i)
    (hJ : 0 < ∑ i, (t i - cell i))
    (hlog : Real.log Q - Real.log F =
      ∑ i, (binaryShiftLog θ a b (-t i) - binaryShiftLog θ a b (-cell i))) :
    F < Q := by
  have h := matched_log_difference_pos (θ := θ) hab ht hmatch hJ
  rw [← hlog, sub_pos] at h
  exact (Real.log_lt_log_iff hF hQ).1 h

noncomputable def quantumFactorial (θ : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, binaryQuantum θ ((j : ℝ) + 1)

theorem quantumFactorial_pos (θ : ℝ) (n : ℕ) : 0 < quantumFactorial θ n :=
  Finset.prod_pos fun _ _ ↦ binaryQuantum_pos (by positivity)

noncomputable def gaussianFactor (θ : ℝ) (d n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, binaryQuantum θ ((d : ℝ) + j + 1) / binaryQuantum θ ((j : ℝ) + 1)

theorem gaussianFactor_pos (θ : ℝ) (d n : ℕ) : 0 < gaussianFactor θ d n :=
  Finset.prod_pos fun _ _ ↦ div_pos (binaryQuantum_pos (by positivity))
    (binaryQuantum_pos (by positivity))

theorem gaussianFactor_eq_quantumFactorial (θ : ℝ) (d n : ℕ) :
    gaussianFactor θ d n = quantumFactorial θ (d + n) /
      (quantumFactorial θ d * quantumFactorial θ n) := by
  have hfact : quantumFactorial θ (d + n) = quantumFactorial θ d *
      ∏ j ∈ Finset.range n, binaryQuantum θ ((d : ℝ) + j + 1) := by
    unfold quantumFactorial
    rw [Finset.prod_range_add]
    simp only [Nat.cast_add]
  unfold gaussianFactor
  rw [Finset.prod_div_distrib, hfact]
  change (∏ j ∈ Finset.range n, binaryQuantum θ ((d : ℝ) + j + 1)) / quantumFactorial θ n = _
  field_simp [(quantumFactorial_pos θ d).ne']

/-- Logarithmic identity for the binary zero group after keeping l positive
color factors. -/
theorem log_gaussianFactor_difference (θ : ℝ) {a b l : ℕ} (ha : l ≤ a) (hab : a ≤ b) :
    Real.log (gaussianFactor θ a (b - l)) - Real.log (gaussianFactor θ b (a - l)) =
      ∑ j ∈ Finset.range l, binaryShiftLog θ a b (-(j : ℝ)) := by
  have hb := ha.trans hab
  have htail (d : ℕ) (hd : l ≤ d) :
      Real.log (quantumFactorial θ d) - Real.log (quantumFactorial θ (d - l)) =
        ∑ j ∈ Finset.range l, Real.log (binaryQuantum θ ((d : ℝ) - j)) := by
    have hfact : quantumFactorial θ d = quantumFactorial θ (d - l) *
        ∏ j ∈ Finset.range l, binaryQuantum θ ((d : ℝ) - j) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd]
      unfold quantumFactorial
      rw [Finset.prod_range_add, ← Finset.prod_range_reflect
        (fun j : ℕ ↦ binaryQuantum θ ((d : ℝ) - j)) l]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      congr 1
      have hj' : j < l := Finset.mem_range.mp hj
      rw [Nat.cast_add, Nat.cast_sub hd, Nat.cast_sub (show j ≤ l - 1 by omega),
        Nat.cast_sub (show 1 ≤ l by omega), Nat.cast_one]
      ring
    rw [hfact, Real.log_mul (quantumFactorial_pos θ (d - l)).ne'
      (Finset.prod_ne_zero_iff.mpr fun j hj ↦ (binaryQuantum_pos (θ := θ)
        (sub_pos.mpr (by exact_mod_cast (Finset.mem_range.mp hj).trans_le hd))).ne'),
      Real.log_prod fun j hj ↦ (binaryQuantum_pos (θ := θ)
        (sub_pos.mpr (by exact_mod_cast (Finset.mem_range.mp hj).trans_le hd))).ne']
    ring
  have hcan : a + (b - l) = b + (a - l) := by omega
  rw [gaussianFactor_eq_quantumFactorial, gaussianFactor_eq_quantumFactorial,
    Real.log_div (quantumFactorial_pos _ _).ne'
      (mul_ne_zero (quantumFactorial_pos _ _).ne' (quantumFactorial_pos _ _).ne'),
    Real.log_div (quantumFactorial_pos _ _).ne'
      (mul_ne_zero (quantumFactorial_pos _ _).ne' (quantumFactorial_pos _ _).ne'),
    Real.log_mul (quantumFactorial_pos _ _).ne' (quantumFactorial_pos _ _).ne',
    Real.log_mul (quantumFactorial_pos _ _).ne' (quantumFactorial_pos _ _).ne', hcan]
  calc
    _ = (Real.log (quantumFactorial θ b) - Real.log (quantumFactorial θ (b - l))) -
        (Real.log (quantumFactorial θ a) - Real.log (quantumFactorial θ (a - l))) := by ring
    _ = _ := by
      rw [htail b hb, htail a ha, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have haj : (j : ℝ) < a := by exact_mod_cast (Finset.mem_range.mp hj).trans_le ha
      have hbj : (j : ℝ) < b := by exact_mod_cast (Finset.mem_range.mp hj).trans_le hb
      rw [binaryShiftLog_eq_log_ratio (by exact_mod_cast hab) (by linarith),
        Real.log_div (binaryQuantum_pos (θ := θ) (show 0 < (b : ℝ) + -(j : ℝ) by linarith)).ne'
          (binaryQuantum_pos (θ := θ) (show 0 < (a : ℝ) + -(j : ℝ) by linarith)).ne']
      simp [sub_eq_add_neg]


noncomputable def binaryHookProduct {ι : Type*} [Fintype ι] (θ : ℝ) (d n : ℕ)
    (cell hook : ι → ℝ) : ℝ :=
  gaussianFactor θ d n * ∏ i, binaryQuantum θ ((d : ℝ) - cell i) / binaryQuantum θ (hook i)

theorem binaryHookProduct_pos {ι : Type*} [Fintype ι] {θ : ℝ} {d n : ℕ}
    {cell hook : ι → ℝ} (hc : ∀ i, cell i < d) (hh : ∀ i, 0 < hook i) :
    0 < binaryHookProduct θ d n cell hook :=
  mul_pos (gaussianFactor_pos _ _ _) (Finset.prod_pos fun i _ ↦
    div_pos (binaryQuantum_pos (sub_pos.mpr (hc i))) (binaryQuantum_pos (hh i)))

theorem log_binaryHookProduct {ι : Type*} [Fintype ι] {θ : ℝ} {d n : ℕ}
    {cell hook : ι → ℝ} (hc : ∀ i, cell i < d) (hh : ∀ i, 0 < hook i) :
    Real.log (binaryHookProduct θ d n cell hook) = Real.log (gaussianFactor θ d n) +
      ∑ i, (Real.log (binaryQuantum θ ((d : ℝ) - cell i)) - Real.log (binaryQuantum θ (hook i))) := by
  unfold binaryHookProduct
  have hpos (i : ι) : 0 < binaryQuantum θ ((d : ℝ) - cell i) / binaryQuantum θ (hook i) :=
    div_pos (binaryQuantum_pos (sub_pos.mpr (hc i))) (binaryQuantum_pos (hh i))
  rw [Real.log_mul (gaussianFactor_pos _ _ _).ne' (Finset.prod_pos fun i _ ↦ hpos i).ne',
    Real.log_prod fun i _ ↦ (hpos i).ne']
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact Real.log_div (binaryQuantum_pos (sub_pos.mpr (hc i))).ne' (binaryQuantum_pos (hh i)).ne'

theorem log_binaryHookProduct_difference {ι : Type*} [Fintype ι]
    (θ : ℝ) {a b l : ℕ} (ha : l ≤ a) (hab : a ≤ b) (τ : ι ≃ Fin l)
    {cell hook : ι → ℝ} (hc : ∀ i, cell i < a) (hh : ∀ i, 0 < hook i) :
    Real.log (binaryHookProduct θ a (b - l) cell hook) -
      Real.log (binaryHookProduct θ b (a - l) cell hook) =
      ∑ i, (binaryShiftLog θ a b (-(τ i).val : ℝ) - binaryShiftLog θ a b (-cell i)) := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hcb (i : ι) : cell i < b := (hc i).trans_le hab'
  have hGaussian :
      Real.log (gaussianFactor θ a (b - l)) - Real.log (gaussianFactor θ b (a - l)) =
        ∑ i, binaryShiftLog θ a b (-(τ i).val : ℝ) := by
    rw [log_gaussianFactor_difference θ ha hab, ← Fin.sum_univ_eq_sum_range]
    exact (τ.sum_comp (fun j : Fin l ↦ binaryShiftLog θ a b (-(j.val : ℝ)))).symm
  have hcell (i : ι) :
      binaryShiftLog θ a b (-cell i) =
        Real.log (binaryQuantum θ ((b : ℝ) - cell i)) -
          Real.log (binaryQuantum θ ((a : ℝ) - cell i)) := by
    rw [binaryShiftLog_eq_log_ratio hab' (by linarith [hc i])]
    simp only [← sub_eq_add_neg]
    exact Real.log_div (binaryQuantum_pos (sub_pos.mpr (hcb i))).ne'
      (binaryQuantum_pos (sub_pos.mpr (hc i))).ne'
  rw [log_binaryHookProduct hc hh, log_binaryHookProduct hcb hh, Finset.sum_sub_distrib]
  simp_rw [hcell, Finset.sum_sub_distrib]
  linarith only [hGaussian]

/-- For a principal term, one strict cell match makes the real target
hook product strictly larger than the source product. -/
theorem binaryHookProduct_strict_of_matching {ι : Type*} [Fintype ι]
    (θ : ℝ) {a b l : ℕ} (ha : l ≤ a) (hab : a < b) (τ : ι ≃ Fin l)
    {cell hook : ι → ℝ} (hh : ∀ i, 0 < hook i)
    (hmatch : ∀ i, cell i ≤ ((τ i).val : ℝ))
    (hJ : 0 < ∑ i, (((τ i).val : ℝ) - cell i)) :
    binaryHookProduct θ b (a - l) cell hook < binaryHookProduct θ a (b - l) cell hook := by
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have ht (i : ι) : ((τ i).val : ℝ) < a := by exact_mod_cast (τ i).isLt.trans_le ha
  have hc (i : ι) : cell i < a := (hmatch i).trans_lt (ht i)
  exact matched_product_strict (binaryHookProduct_pos (fun i ↦ (hc i).trans hab') hh)
    (binaryHookProduct_pos hc hh) hab' ht hmatch hJ
    (log_binaryHookProduct_difference θ ha hab.le τ hc hh)


theorem thetaLogDeriv_drop_bound {θ a b M B : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ M) (hB : |θ| * M ≤ B) :
    thetaLogDeriv θ b - thetaLogDeriv θ a ≤
      -(Real.exp (-3 * B) / M^2) * (b - a) := by
  have hB₀ : 0 ≤ B := (mul_nonneg (abs_nonneg θ) (ha.le.trans (hab.trans hb))).trans hB
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hcont : ContinuousOn (thetaLogDeriv θ) (Icc a b) :=
    continuousOn_of_forall_continuousAt fun x hx ↦
      (hasDerivAt_thetaLogDeriv θ (ha.trans_le hx.1)).continuousAt
  obtain ⟨x, hx, hderiv⟩ := exists_hasDerivAt_eq_slope (thetaLogDeriv θ) (thetaLogSecond θ)
    hlt hcont (fun y hy ↦ hasDerivAt_thetaLogDeriv θ (ha.trans hy.1))
  have hxM : x ≤ M := hx.2.le.trans hb
  have hs := thetaLogSecond_le (ha.trans hx.1) hxM hB₀
    ((mul_le_mul_of_nonneg_left hxM (abs_nonneg θ)).trans hB)
  rw [hderiv, div_le_iff₀ (sub_pos.mpr hlt)] at hs
  exact hs

/-- A lower bound on the matched real log difference, retaining both the
degree gap and the total displacement. -/
theorem binaryShiftLog_drop_bound {θ a b t s M B : ℝ}
    (hab : a ≤ b) (ht : -a < t) (hts : t ≤ s) (hs : b + s ≤ M)
    (hB : |θ| * M ≤ B) :
    (Real.exp (-3 * B) / M^2) * (b - a) * (s - t) ≤
      binaryShiftLog θ a b t - binaryShiftLog θ a b s := by
  rcases hts.eq_or_lt with (rfl | hl)
  · simp
  have hcont : ContinuousOn (binaryShiftLog θ a b) (Icc t s) :=
    continuousOn_of_forall_continuousAt fun x hx ↦
      (hasDerivAt_binaryShiftLog hab (ht.trans_le hx.1)).continuousAt
  obtain ⟨x, hx, hderiv⟩ := exists_hasDerivAt_eq_slope (binaryShiftLog θ a b)
    (fun y ↦ thetaLogDeriv θ (b + y) - thetaLogDeriv θ (a + y)) hl hcont
      (fun y hy ↦ hasDerivAt_binaryShiftLog hab (ht.trans hy.1))
  have hb : b + x ≤ M := by linarith [hx.2]
  have hdrop := thetaLogDeriv_drop_bound (θ := θ)
    (show 0 < a + x by linarith [hx.1]) (show a + x ≤ b + x by linarith) hb hB
  rw [hderiv, div_le_iff₀ (sub_pos.mpr hl)] at hdrop
  linarith only [hdrop]

theorem matched_log_difference_lower_bound {ι : Type*} [Fintype ι]
    {θ a b M B : ℝ} (hab : a ≤ b) {t cell : ι → ℝ}
    (ht : ∀ i, t i < a) (hmatch : ∀ i, cell i ≤ t i) (hM : ∀ i, b - cell i ≤ M)
    (hB : |θ| * M ≤ B) :
    (Real.exp (-3 * B) / M^2) * (b - a) * (∑ i, (t i - cell i)) ≤
      ∑ i, (binaryShiftLog θ a b (-t i) - binaryShiftLog θ a b (-cell i)) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa only [neg_sub_neg] using binaryShiftLog_drop_bound (θ := θ) hab
      (show -a < -t i by linarith [ht i]) (neg_le_neg (hmatch i))
      (by simpa only [sub_eq_add_neg] using hM i) hB

end Foulkes.FixedScale
