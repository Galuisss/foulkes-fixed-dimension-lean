import Foulkes.FixedScale.BinaryHeadLog
import Foulkes.FixedScale.BinaryBoseBounds
import Foulkes.FixedScale.BinaryZeroVariance

open Set
open scoped BigOperators

namespace Foulkes.FixedScale

private theorem binaryScaledLogKernel_second_positive {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    iteratedDeriv 2 (binaryScaledLogKernel t) (β : ℂ) =
      ((1/β^2-binaryJ β t : ℝ) : ℂ) := by
  let c : ℝ := t/2
  let w := c*β
  have hc : 0 < c := by positivity
  have hw : 0 < w := mul_pos hc hβ
  rw [binaryScaledLogKernel_comp,iteratedDeriv_mul_left]
  change ((c : ℂ)^2)*iteratedDeriv 2 logNormalizedSinh ((c : ℂ)*(β : ℂ)) = _
  rw [← Complex.ofReal_mul]
  simp only [iteratedDeriv_succ,iteratedDeriv_zero]
  have hr : 0 < ((w : ℝ) : ℂ).re := by simpa only [Complex.ofReal_re] using hw
  have hi : |((w : ℝ) : ℂ).im| < 1 := by simp
  rw [logNormalizedSinh_second_eq_exp_tail hr hi]
  have hq : sinhExpTail (w : ℂ) = (Real.exp (-(β*t)) : ℂ) := by
    unfold sinhExpTail
    rw [Complex.ofReal_exp]
    congr 1
    dsimp [w,c]
    push_cast
    ring
  rw [hq]
  have hB : Real.exp (β*t)-1 ≠ 0 := (sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (mul_pos hβ ht))).ne'
  have hB' : 1-(Real.exp (β*t))⁻¹ ≠ 0 := by
    intro he
    exact hB (sub_eq_zero.mpr (inv_eq_one.mp (sub_eq_zero.mp he).symm))
  have hReal : c^2*(1/w^2-4*Real.exp (-(β*t))/(1-Real.exp (-(β*t)))^2) =
      1/β^2-binaryJ β t := by
    unfold binaryJ
    rw [Real.exp_neg]
    dsimp [w,c]
    have hE := Real.exp_ne_zero (β*t)
    field_simp [hB,hB',hE,hβ.ne',ht.ne']
    ring
  exact_mod_cast hReal

theorem binaryScaledLogKernel_analyticAt_real {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    AnalyticAt ℂ (binaryScaledLogKernel t) (β : ℂ) := by
  rw [binaryScaledLogKernel_comp]
  let c : ℂ := ((t/2 : ℝ) : ℂ)
  let w : ℂ := c*(β : ℂ)
  have hw : w = (((t/2)*β : ℝ) : ℂ) := by simp only [w,c,Complex.ofReal_mul]
  have hA : AnalyticAt ℂ logNormalizedSinh w := by
    rw [hw]
    change AnalyticAt ℂ (fun z ↦ Complex.log (normalizedSinh z)) _
    exact (analyticAt_normalizedSinh _).clog (normalizedSinh_mem_slitPlane_ofReal _ (by positivity))
  have hlin : AnalyticAt ℂ (fun v : ℂ ↦ c*v) (β : ℂ) := by fun_prop
  exact AnalyticAt.fun_comp (f := fun v : ℂ ↦ c*v) (g := logNormalizedSinh) hA hlin

theorem binaryCommonContent_ge_hook {K d i j : ℕ} (hd : 3*K ≤ d) {m : Fin K → ℕ}
    (hm : m ∈ binarySmallCountSet K i j) {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) (s : BinaryCommonCells rows) :
    binaryCommonHook s ≤ binaryCommonContent d s := by
  have hH : binaryCommonHook s ≤ 2*K := binaryCommonHookLength_le_twice_tail hm hrows s
  have hshift := (abs_le.mp (binaryCommonCellShift_abs_le_tail hm hrows s)).2
  have hv := s.1.isLt
  have hr := s.2.1.isLt
  have h₁ : s.1.val+1 ≤ d := by omega
  have h₂ : s.2.1.val ≤ d-(s.1.val+1) := by omega
  have hEq : (binaryCommonContent d s : ℝ) = (d : ℝ)-binaryCommonCellShift s := by
    simp only [binaryCommonContent,binaryCommonCellShift,Nat.cast_add,Nat.cast_one,
      Nat.cast_sub h₁,Nat.cast_sub h₂]
    ring
  have hd' : (3 : ℝ)*K ≤ d := by exact_mod_cast hd
  exact_mod_cast (show (binaryCommonHook s : ℝ) ≤ (binaryCommonContent d s : ℝ) by
    rw [hEq]
    have hH' : (binaryCommonHook s : ℝ) ≤ 2*K := by exact_mod_cast hH
    linarith only [hH',hshift,hd'])

/-- At positive tilt, the full logarithmic Hessian splits into the
Gaussian block's variance and individual hook contributions. -/
theorem binaryCommonHeadLog_variance_positive {K d n i j : ℕ} (hd : 3*K ≤ d)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j) {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) {β : ℝ} (hβ : 0 < β) :
    (iteratedDeriv 2 (binaryCommonHeadLog d n m rows) (β : ℂ)).re =
      binaryGaussianVariance β d (n-∑ v, m v) +
        ∑ s : BinaryCommonCells rows, (binaryJ β (binaryCommonHook s) -
          binaryJ β (binaryCommonContent d s)) := by
  let q := n-∑ v, m v
  let g (j : ℕ) (v : ℂ) := binaryScaledLogKernel ((d : ℝ)+j+1) v -
    binaryScaledLogKernel ((j : ℝ)+1) v
  let f (s : BinaryCommonCells rows) (v : ℂ) := binaryScaledLogKernel (binaryCommonContent d s) v -
    binaryScaledLogKernel (binaryCommonHook s) v
  have hA₁ (j : ℕ) : AnalyticAt ℂ (g j) (β : ℂ) :=
    (binaryScaledLogKernel_analyticAt_real hβ.le (by positivity)).sub
      (binaryScaledLogKernel_analyticAt_real hβ.le (by positivity))
  have hA₂ (s : BinaryCommonCells rows) : AnalyticAt ℂ (f s) (β : ℂ) :=
    (binaryScaledLogKernel_analyticAt_real hβ.le (by positivity)).sub
      (binaryScaledLogKernel_analyticAt_real hβ.le (by positivity))
  change (iteratedDeriv 2 (fun v : ℂ ↦
    (∑ j ∈ Finset.range q, g j v)+(∑ s, f s v)) (β : ℂ)).re = _
  rw [iteratedDeriv_fun_add
      (Finset.analyticAt_fun_sum _ (fun j _ ↦ hA₁ j)).contDiffAt
      (Finset.analyticAt_fun_sum _ (fun s _ ↦ hA₂ s)).contDiffAt,
    iteratedDeriv_fun_sum (fun j _ ↦ (hA₁ j).contDiffAt),
    iteratedDeriv_fun_sum (fun s _ ↦ (hA₂ s).contDiffAt),Complex.add_re]
  have hg (j : ℕ) : (iteratedDeriv 2 (g j) (β : ℂ)).re =
      binaryJ β ((j : ℝ)+1)-binaryJ β ((d : ℝ)+j+1) := by
    unfold g
    rw [iteratedDeriv_fun_sub
      (binaryScaledLogKernel_analyticAt_real hβ.le (by positivity : 0 ≤ (d : ℝ)+j+1)).contDiffAt
      (binaryScaledLogKernel_analyticAt_real hβ.le (by positivity : 0 ≤ (j : ℝ)+1)).contDiffAt,
      binaryScaledLogKernel_second_positive hβ (by positivity),
      binaryScaledLogKernel_second_positive hβ (by positivity),Complex.sub_re,
      Complex.ofReal_re,Complex.ofReal_re]
    ring
  have hf (s : BinaryCommonCells rows) : (iteratedDeriv 2 (f s) (β : ℂ)).re =
      binaryJ β (binaryCommonHook s)-binaryJ β (binaryCommonContent d s) := by
    have hle : binaryCommonHook s ≤ binaryCommonContent d s := binaryCommonContent_ge_hook hd hm hrows s
    have hH : 0 < binaryCommonHook s := binaryHookLength_pos s.2.2.isLt
    have hC : 0 < binaryCommonContent d s := hH.trans_le hle
    unfold f
    rw [iteratedDeriv_fun_sub
      (binaryScaledLogKernel_analyticAt_real hβ.le (by positivity : 0 ≤ (binaryCommonContent d s : ℝ))).contDiffAt
      (binaryScaledLogKernel_analyticAt_real hβ.le (by positivity : 0 ≤ (binaryCommonHook s : ℝ))).contDiffAt,
      binaryScaledLogKernel_second_positive hβ (by exact_mod_cast hC),
      binaryScaledLogKernel_second_positive hβ (by exact_mod_cast hH),Complex.sub_re,
      Complex.ofReal_re,Complex.ofReal_re]
    ring
  simp_rw [Complex.re_sum,hg,hf,binaryGaussianVariance]
  rfl

/-- The full positive-tilt variance dominates the Gaussian variance. -/
theorem binaryCommonHeadLog_variance_lower_positive {K d n i j : ℕ} (hd : 3*K ≤ d)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j) {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) {β : ℝ} (hβ : 0 < β) :
    binaryGaussianVariance β d (n-∑ v, m v) ≤
      (iteratedDeriv 2 (binaryCommonHeadLog d n m rows) (β : ℂ)).re := by
  rw [binaryCommonHeadLog_variance_positive hd hm hrows hβ]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro s _
  have hle : binaryCommonHook s ≤ binaryCommonContent d s := binaryCommonContent_ge_hook hd hm hrows s
  have hH : 0 < binaryCommonHook s := binaryHookLength_pos s.2.2.isLt
  have hC : 0 < binaryCommonContent d s := hH.trans_le hle
  exact sub_nonneg.mpr ((binaryJ_strictAntiOn hβ).antitoneOn
    (show (binaryCommonHook s : ℝ) ∈ Ioi (0 : ℝ) from mem_Ioi.mpr (by exact_mod_cast hH))
    (show (binaryCommonContent d s : ℝ) ∈ Ioi (0 : ℝ) from mem_Ioi.mpr (by exact_mod_cast hC))
    (show (binaryCommonHook s : ℝ) ≤ binaryCommonContent d s by exact_mod_cast hle))

/-- The full positive-tilt variance is bounded by the Gaussian and
positive-color contributions on their distinct scales. -/
theorem binaryCommonHeadLog_variance_upper_positive {K d n i j : ℕ} (hd : 3*K ≤ d)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j) {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) {β : ℝ} (hβ : 0 < β) :
    (iteratedDeriv 2 (binaryCommonHeadLog d n m rows) (β : ℂ)).re ≤
      8/β^3+4*(K : ℝ)/β^2 := by
  rw [binaryCommonHeadLog_variance_positive hd hm hrows hβ]
  apply add_le_add (binaryGaussianVariance_upper hβ d _)
  have hw := (Finset.mem_filter.mp hm).2
  have hl : (∑ v, m v) ≤ K := (binaryWeightedCounts_ge_total m).trans (by omega)
  calc
    _ ≤ ∑ _ : BinaryCommonCells rows, (4/β^2) := by
      apply Finset.sum_le_sum
      intro s _
      have hH : (0 : ℝ) < binaryCommonHook s := by exact_mod_cast binaryHookLength_pos s.2.2.isLt
      have hG : 0 ≤ binaryJ β (binaryCommonContent d s) := by unfold binaryJ; positivity
      apply (sub_le_self _ hG).trans ((binaryJ_le_exp hβ hH).trans ?_)
      have hE : Real.exp (-(β * (binaryCommonHook s : ℝ))/2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith only [mul_nonneg hβ.le hH.le])
      exact (mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq (mul_one _)
    _ = ((∑ v, m v : ℕ) : ℝ)*(4/β^2) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_congr (binaryCommonRowMajor hrows),
        Fintype.card_fin,nsmul_eq_mul]
    _ ≤ (K : ℝ)*(4/β^2) := mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)
    _ = _ := by ring

private theorem binaryScaledLogKernel_first_at_zero (t : ℝ) :
    iteratedDeriv 1 (binaryScaledLogKernel t) 0 = 0 := by
  rw [binaryScaledLogKernel_comp,iteratedDeriv_mul_left]
  simp only [mul_zero,iteratedDeriv_succ,iteratedDeriv_zero,logNormalizedSinh_first_zero]

/-- Zero tilt gives no linear phase in the true common head logarithm. -/
theorem binaryCommonHeadLog_first_at_zero {K d n : ℕ} (m : Fin K → ℕ) (rows : BinarySmallShapes K) :
    deriv (binaryCommonHeadLog d n m rows) 0 = 0 := by
  let q := n-∑ v, m v
  let g (j : ℕ) (v : ℂ) := binaryScaledLogKernel ((d : ℝ)+j+1) v-
    binaryScaledLogKernel ((j : ℝ)+1) v
  let f (s : BinaryCommonCells rows) (v : ℂ) := binaryScaledLogKernel (binaryCommonContent d s) v-
    binaryScaledLogKernel (binaryCommonHook s) v
  have hPair (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
      AnalyticAt ℂ (fun v ↦ binaryScaledLogKernel t v-binaryScaledLogKernel u v) 0 ∧
      iteratedDeriv 1 (fun v ↦ binaryScaledLogKernel t v-binaryScaledLogKernel u v) 0 = 0 := by
    have h1 := binaryScaledLogKernel_analyticAt_real (show (0 : ℝ) ≤ 0 by rfl) ht
    have h2 := binaryScaledLogKernel_analyticAt_real (show (0 : ℝ) ≤ 0 by rfl) hu
    change AnalyticAt ℂ (binaryScaledLogKernel t) 0 at h1
    change AnalyticAt ℂ (binaryScaledLogKernel u) 0 at h2
    exact ⟨h1.sub h2,by rw [iteratedDeriv_fun_sub h1.contDiffAt h2.contDiffAt,
      binaryScaledLogKernel_first_at_zero,binaryScaledLogKernel_first_at_zero,sub_zero]⟩
  have hg (j : ℕ) : AnalyticAt ℂ (g j) 0 ∧ iteratedDeriv 1 (g j) 0 = 0 := hPair _ _ (by positivity) (by positivity)
  have hf (s : BinaryCommonCells rows) : AnalyticAt ℂ (f s) 0 ∧ iteratedDeriv 1 (f s) 0 = 0 :=
    hPair _ _ (by positivity) (by positivity)
  have he : iteratedDeriv 1 (fun v : ℂ ↦ (∑ j ∈ Finset.range q, g j v)+(∑ s, f s v)) 0 = 0 := by
    rw [iteratedDeriv_fun_add (Finset.analyticAt_fun_sum _ (fun j _ ↦ (hg j).1)).contDiffAt
      (Finset.analyticAt_fun_sum _ (fun s _ ↦ (hf s).1)).contDiffAt,
      iteratedDeriv_fun_sum (fun j _ ↦ (hg j).1.contDiffAt),iteratedDeriv_fun_sum (fun s _ ↦ (hf s).1.contDiffAt)]
    simp only [(hg _).2,(hf _).2,Finset.sum_const_zero,add_zero]
  change deriv (fun v : ℂ ↦ (∑ j ∈ Finset.range q, g j v)+(∑ s, f s v)) 0 = 0
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using he

/-- The variance at zero tilt dominates the exact Gaussian block variance. -/
theorem binaryCommonHeadLog_variance_lower_zero {K d n i j : ℕ} (hd : 3*K ≤ d)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j) {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) :
    let q := n-∑ v, m v
    (d : ℝ)*q*(d+q+1)/12 ≤ (iteratedDeriv 2 (binaryCommonHeadLog d n m rows) 0).re := by
  intro q
  let g (j : ℕ) (v : ℂ) := binaryScaledLogKernel ((d : ℝ)+j+1) v-
    binaryScaledLogKernel ((j : ℝ)+1) v
  let f (s : BinaryCommonCells rows) (v : ℂ) := binaryScaledLogKernel (binaryCommonContent d s) v-
    binaryScaledLogKernel (binaryCommonHook s) v
  have hA (t : ℝ) (ht : 0 ≤ t) : AnalyticAt ℂ (binaryScaledLogKernel t) 0 :=
    binaryScaledLogKernel_analyticAt_real (β := 0) (by norm_num) ht
  have hg (j : ℕ) : AnalyticAt ℂ (g j) 0 := (hA _ (by positivity)).sub (hA _ (by positivity))
  have hf (s : BinaryCommonCells rows) : AnalyticAt ℂ (f s) 0 :=
    (hA _ (by positivity)).sub (hA _ (by positivity))
  have hG : AnalyticAt ℂ (binaryGaussianLog d q) 0 := Finset.analyticAt_fun_sum _ (fun j _ ↦ hg j)
  change _ ≤ (iteratedDeriv 2 (fun v : ℂ ↦ binaryGaussianLog d q v+(∑ s, f s v)) 0).re
  rw [iteratedDeriv_fun_add hG.contDiffAt (Finset.analyticAt_fun_sum _ (fun s _ ↦ (hf s))).contDiffAt,
    binaryGaussianLog_second_at_zero,iteratedDeriv_fun_sum (fun s _ ↦ (hf s).contDiffAt),
    Complex.add_re,Complex.re_sum]
  have hg' : ((d : ℂ)*q*(d+q+1)/12).re = (d : ℝ)*q*(d+q+1)/12 := by
    rw [show (d : ℂ)*q*(d+q+1)/12 = (((d : ℝ)*q*(d+q+1)/12 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [hg']
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro s _
  have hle : (binaryCommonHook s : ℝ) ≤ binaryCommonContent d s := by
    exact_mod_cast binaryCommonContent_ge_hook hd hm hrows s
  have he : (iteratedDeriv 2 (f s) 0).re =
      ((binaryCommonContent d s : ℝ)^2-(binaryCommonHook s : ℝ)^2)/12 := by
    unfold f
    rw [iteratedDeriv_fun_sub (hA _ (by positivity)).contDiffAt (hA _ (by positivity)).contDiffAt]
    change (iteratedDeriv 2 (fun z : ℂ ↦ logNormalizedSinh ((((binaryCommonContent d s : ℝ) : ℂ))*z/2)) 0 -
      iteratedDeriv 2 (fun z : ℂ ↦ logNormalizedSinh ((((binaryCommonHook s : ℝ) : ℂ))*z/2)) 0).re = _
    rw [iteratedDeriv_binary_log_kernel_at_zero,iteratedDeriv_binary_log_kernel_at_zero]
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,
      show (12 : ℂ) = ((12 : ℝ) : ℂ) from rfl,← Complex.ofReal_div,← Complex.ofReal_div,
      ← Complex.ofReal_sub,Complex.ofReal_re]
    ring
  rw [he]
  exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by positivity) hle 2)) (by norm_num)

/-- On the bounded binary scale, the whole head variance is bounded
by the number of factors times the square of their common scale. -/
theorem binaryCommonHeadLog_variance_upper_compact :
    ∃ C : ℝ, 0 < C ∧ ∀ {K d n i j : ℕ}, 2*K ≤ d → K ≤ n →
      ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ {rows : BinarySmallShapes K}, rows ∈ binarySmallShapeSet m →
      ∀ {β R : ℝ}, 0 ≤ β → 0 < R → ((d+n+K : ℕ) : ℝ) ≤ R →
      (iteratedDeriv 2 (binaryCommonHeadLog d n m rows) (β : ℂ)).re ≤ C*n*R^2 := by
  obtain ⟨η,C,hη,hC,h⟩ := binaryCommonHeadLog_derivatives_bounded (Or.inl rfl : (2 : ℕ) = 2 ∨ 2 = 3)
  refine ⟨C,hC,?_⟩
  intro K d n i j hd hn m hm rows hrows β R hβ hR hN
  refine (Complex.re_le_norm _).trans ?_
  have hh := (h hd hn hm hrows (θ := 0) hβ hR (by simpa only [abs_zero,mul_zero] using hη.le)
    (Or.inl hN)).2.2
  simpa only [binaryVerticalPoint,Complex.ofReal_zero,zero_mul,add_zero] using hh

end Foulkes.FixedScale
