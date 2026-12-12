import Foulkes.FixedScale.BinaryHeadVariance

open Set
open scoped BigOperators

namespace Foulkes.FixedScale

private theorem binaryScaledLogKernel_deriv_positive {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    deriv (binaryScaledLogKernel t) (β : ℂ) = ((t/2+binaryBose β t-1/β : ℝ) : ℂ) := by
  let c : ℝ := t/2
  let w : ℝ := c*β
  have hc : 0 < c := by positivity
  have hw : 0 < w := mul_pos hc hβ
  rw [binaryScaledLogKernel_comp,deriv_comp_mul_left,smul_eq_mul]
  change (c : ℂ)*deriv logNormalizedSinh ((c : ℂ)*(β : ℂ)) = _
  rw [← Complex.ofReal_mul]
  have hr : 0 < ((w : ℝ) : ℂ).re := by simpa only [Complex.ofReal_re] using hw
  have hi : |((w : ℝ) : ℂ).im| < 1 := by simp
  rw [logNormalizedSinh_deriv_eq_exp_tail hr hi]
  have hq : sinhExpTail (w : ℂ) = (Real.exp (-(β*t)) : ℂ) := by
    unfold sinhExpTail
    rw [Complex.ofReal_exp]
    congr 1
    dsimp [w,c]
    push_cast
    ring
  rw [hq]
  have hB : Real.exp (β*t)-1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβ ht))).ne'
  have hB' : 1-(Real.exp (β*t))⁻¹ ≠ 0 := by
    intro he
    exact hB (sub_eq_zero.mpr (inv_eq_one.mp (sub_eq_zero.mp he).symm))
  have he : c*(1+2*Real.exp (-(β*t))/(1-Real.exp (-(β*t)))-w⁻¹) =
      t/2+binaryBose β t-1/β := by
    unfold binaryBose
    rw [Real.exp_neg]
    dsimp [w,c]
    field_simp [hB,hB',Real.exp_ne_zero,hβ.ne',ht.ne']
  exact_mod_cast he

/-- The top exponent represented by the Gaussian and hook factors
of an actual common head. -/
noncomputable def binaryCommonHeadTop {K : ℕ} (d n : ℕ) (m : Fin K → ℕ)
    (rows : BinarySmallShapes K) : ℝ :=
  (d : ℝ)*(n-∑ v, m v : ℕ)/2+
    ∑ s : BinaryCommonCells rows, ((binaryCommonContent d s : ℝ)-binaryCommonHook s)/2

private theorem binaryScaledLogKernel_slope_difference {β t s : ℝ}
    (hβ : 0 < β) (ht : 0 < t) (hs : 0 < s) :
    (iteratedDeriv 1 (fun v ↦ binaryScaledLogKernel s v-binaryScaledLogKernel t v) (β : ℂ)).re =
      (s-t)/2-(binaryBose β t-binaryBose β s) := by
  rw [iteratedDeriv_fun_sub (binaryScaledLogKernel_analyticAt_real hβ.le hs.le).contDiffAt
    (binaryScaledLogKernel_analyticAt_real hβ.le ht.le).contDiffAt]
  simp only [iteratedDeriv_succ,iteratedDeriv_zero,binaryScaledLogKernel_deriv_positive hβ hs,
    binaryScaledLogKernel_deriv_positive hβ ht,Complex.sub_re,Complex.ofReal_re]
  ring

/-- The derivative of the actual head logarithm is the top exponent
minus the Gaussian and positive-color Bose deficits. -/
theorem binaryCommonHeadLog_slope_positive {K d n i j : ℕ} (hd : 3*K ≤ d)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j) {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) {β : ℝ} (hβ : 0 < β) :
    (deriv (binaryCommonHeadLog d n m rows) (β : ℂ)).re =
      binaryGaussianSlope β d (n-∑ v, m v) +
        ∑ s : BinaryCommonCells rows, (((binaryCommonContent d s : ℝ)-binaryCommonHook s)/2-
          (binaryBose β (binaryCommonHook s)-binaryBose β (binaryCommonContent d s))) := by
  let q := n-∑ v, m v
  let f (s : BinaryCommonCells rows) (v : ℂ) := binaryScaledLogKernel (binaryCommonContent d s) v-
    binaryScaledLogKernel (binaryCommonHook s) v
  let g (j : ℕ) (v : ℂ) := binaryScaledLogKernel ((d : ℝ)+j+1) v-
    binaryScaledLogKernel ((j : ℝ)+1) v
  have hA (t : ℝ) (ht : 0 ≤ t) := binaryScaledLogKernel_analyticAt_real hβ.le ht
  have hG (j : ℕ) : AnalyticAt ℂ (g j) (β : ℂ) := (hA _ (by positivity)).sub (hA _ (by positivity))
  have hF (s : BinaryCommonCells rows) : AnalyticAt ℂ (f s) (β : ℂ) := (hA _ (by positivity)).sub (hA _ (by positivity))
  change (deriv (fun v : ℂ ↦ (∑ j ∈ Finset.range q, g j v)+(∑ s, f s v)) (β : ℂ)).re = _
  rw [← iteratedDeriv_one]
  rw [iteratedDeriv_fun_add (Finset.analyticAt_fun_sum _ (fun j _ ↦ hG j)).contDiffAt
    (Finset.analyticAt_fun_sum _ (fun s _ ↦ hF s)).contDiffAt,
    iteratedDeriv_fun_sum (fun j _ ↦ (hG j).contDiffAt),iteratedDeriv_fun_sum (fun s _ ↦ (hF s).contDiffAt),
    Complex.add_re,Complex.re_sum,Complex.re_sum]
  have hFG (j : ℕ) : (iteratedDeriv 1 (g j) (β : ℂ)).re =
      (d : ℝ)/2-(binaryBose β ((j : ℝ)+1)-binaryBose β ((d : ℝ)+j+1)) := by
    exact (binaryScaledLogKernel_slope_difference hβ (by positivity : 0 < (j : ℝ)+1)
      (by positivity : 0 < (d : ℝ)+j+1)).trans (by ring)
  have hFS (s : BinaryCommonCells rows) : (iteratedDeriv 1 (f s) (β : ℂ)).re =
      ((binaryCommonContent d s : ℝ)-binaryCommonHook s)/2-
        (binaryBose β (binaryCommonHook s)-binaryBose β (binaryCommonContent d s)) := by
    have hH : 0 < binaryCommonHook s := binaryHookLength_pos s.2.2.isLt
    have hC : 0 < binaryCommonContent d s := hH.trans_le (binaryCommonContent_ge_hook hd hm hrows s)
    exact binaryScaledLogKernel_slope_difference hβ (by exact_mod_cast hH) (by exact_mod_cast hC)
  simp_rw [hFG,hFS]
  unfold binaryGaussianSlope
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  dsimp only [q]
  ring

/-- The whole head's deficit below its top exponent is bounded above
by the Gaussian β⁻² contribution and K positive-color Bose factors. -/
theorem binaryCommonHead_deficit_upper {K d n i j : ℕ} (hd : 3*K ≤ d)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j) {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) {β : ℝ} (hβ : 0 < β) :
    binaryCommonHeadTop d n m rows-(deriv (binaryCommonHeadLog d n m rows) (β : ℂ)).re ≤
      2/β^2+(K : ℝ)/β := by
  rw [binaryCommonHeadLog_slope_positive hd hm hrows hβ]
  unfold binaryCommonHeadTop
  let q := n-∑ v, m v
  have he : ((d : ℝ)*q/2+∑ s : BinaryCommonCells rows,
      ((binaryCommonContent d s : ℝ)-binaryCommonHook s)/2) -
      (binaryGaussianSlope β d q+∑ s : BinaryCommonCells rows,
        (((binaryCommonContent d s : ℝ)-binaryCommonHook s)/2-
          (binaryBose β (binaryCommonHook s)-binaryBose β (binaryCommonContent d s)))) =
      ((d : ℝ)*q/2-binaryGaussianSlope β d q)+(∑ s : BinaryCommonCells rows,
        (binaryBose β (binaryCommonHook s)-binaryBose β (binaryCommonContent d s))) := by
    rw [Finset.sum_sub_distrib]
    ring
  change _ ≤ _
  rw [he]
  apply add_le_add (binaryGaussianDeficit_upper hβ d q)
  have hl : ∑ v, m v ≤ K := (binaryWeightedCounts_ge_total m).trans
    (by have hw := (Finset.mem_filter.mp hm).2; omega)
  calc
    _ ≤ ∑ _ : BinaryCommonCells rows, 1/β := by
      apply Finset.sum_le_sum
      intro s _
      have hH : (0 : ℝ) < binaryCommonHook s := by exact_mod_cast binaryHookLength_pos s.2.2.isLt
      have hC : 0 ≤ (binaryCommonContent d s : ℝ) := by positivity
      have hC' : 0 ≤ binaryBose β (binaryCommonContent d s) := by
        unfold binaryBose
        exact div_nonneg hC (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hβ.le hC)))
      have hE : Real.exp (-(β*(binaryCommonHook s : ℝ))/2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith only [mul_nonneg hβ.le hH.le])
      exact (sub_le_self _ hC').trans ((binaryBose_le_exp hβ hH).trans
        ((mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq (by rw [mul_one,one_div])))
    _ = ((∑ v, m v : ℕ) : ℝ)*(1/β) := by
      rw [Finset.sum_const,Finset.card_univ,binaryCommonCells_card hrows,nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hl) hβ.le

private theorem binaryCommonContent_eq_shift {K d : ℕ} (hd : 2*K ≤ d)
    {rows : BinarySmallShapes K} (s : BinaryCommonCells rows) :
    (binaryCommonContent d s : ℝ) = (d : ℝ)-binaryCommonCellShift s := by
  have hv := s.1.isLt
  have hr := s.2.1.isLt
  have h₁ : s.1.val+1 ≤ d := by omega
  have h₂ : s.2.1.val ≤ d-(s.1.val+1) := by omega
  simp only [binaryCommonContent,binaryCommonCellShift,Nat.cast_add,Nat.cast_one,
    Nat.cast_sub h₁,Nat.cast_sub h₂]
  ring

/-- The top exponent differs from the middle of the full degree by
at most a quadratic error in the tail size. -/
theorem binaryCommonHeadTop_close {K d n i j : ℕ} (hd : 2*K ≤ d) (hn : K ≤ n)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j) {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) :
    |binaryCommonHeadTop d n m rows-(d : ℝ)*n/2| ≤ (3/2 : ℝ)*(K : ℝ)^2 := by
  let l := ∑ v, m v
  have hl : l ≤ K := (binaryWeightedCounts_ge_total m).trans
    (by have hw := (Finset.mem_filter.mp hm).2; omega)
  have hln : l ≤ n := hl.trans hn
  have hcard := binaryCommonCells_card hrows
  have heq : binaryCommonHeadTop d n m rows-(d : ℝ)*n/2 =
      -(∑ s : BinaryCommonCells rows, (binaryCommonCellShift s+(binaryCommonHook s : ℝ))/2) := by
    unfold binaryCommonHeadTop
    simp_rw [binaryCommonContent_eq_shift hd]
    have he (s : BinaryCommonCells rows) : ((d : ℝ)-binaryCommonCellShift s-(binaryCommonHook s : ℝ))/2 =
        (d : ℝ)/2-(binaryCommonCellShift s+(binaryCommonHook s : ℝ))/2 := by ring
    simp_rw [he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul]
    rw [Nat.cast_sub hln]
    ring
  rw [heq,abs_neg]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ : BinaryCommonCells rows, (3/2 : ℝ)*K := by
      apply Finset.sum_le_sum
      intro s _
      have hs := binaryCommonCellShift_abs_le_tail hm hrows s
      have hh : (binaryCommonHook s : ℝ) ≤ 2*K := by exact_mod_cast binaryCommonHookLength_le_twice_tail hm hrows s
      rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine (div_le_div_of_nonneg_right (abs_add_le ..) (by norm_num)).trans ?_
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ binaryCommonHook s)]
      linarith only [hs,hh]
    _ = (l : ℝ)*((3/2 : ℝ)*K) := by
      rw [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (show (l : ℝ) ≤ K by exact_mod_cast hl)
      (by positivity : 0 ≤ (3/2 : ℝ)*K)).trans_eq (by ring)

noncomputable def binaryCommonHeadSlope {K : ℕ} (d n : ℕ) (m : Fin K → ℕ)
    (rows : BinarySmallShapes K) (β : ℝ) : ℝ := (deriv (binaryCommonHeadLog d n m rows) (β : ℂ)).re

private theorem hasDerivAt_binaryCommonHeadSlope {K d n i j : ℕ} (hd : 2*K ≤ d) (hn : K ≤ n)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j) {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) {β : ℝ} (hβ : 0 ≤ β) :
    HasDerivAt (binaryCommonHeadSlope d n m rows)
      (iteratedDeriv 2 (binaryCommonHeadLog d n m rows) (β : ℂ)).re β := by
  obtain ⟨η,C,hη,_hC,h⟩ := binaryCommonHeadLog_bounded_third
  have hA := (h hd hn hm hrows (θ := 0) (R := ((d+n+K : ℕ) : ℝ)+1) hβ (by positivity)
    (by simpa only [abs_zero,mul_zero] using hη.le) (Or.inl (by linarith))).2.1
  have hA' : AnalyticAt ℂ (binaryCommonHeadLog d n m rows) (β : ℂ) := by
    simpa only [binaryVerticalPoint,Complex.ofReal_zero,zero_mul,add_zero] using hA
  change HasDerivAt (fun t : ℝ ↦ (deriv (binaryCommonHeadLog d n m rows) (t : ℂ)).re) _ β
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using
    hA'.deriv.differentiableAt.hasDerivAt.real_of_complex

/-- The logarithmic slope of an actual binary head is strictly
increasing from zero when its Gaussian block is nonempty. -/
theorem binaryCommonHeadSlope_strictMonoOn {K d n i j : ℕ} (hd : 3*K ≤ d) (hn : K ≤ n)
    (hd₀ : 0 < d) {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j)
    (hq : 0 < n-∑ v, m v) {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m) :
    StrictMonoOn (binaryCommonHeadSlope d n m rows) (Ici 0) := by
  have hd' : 2*K ≤ d := by omega
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun t ht ↦
    (hasDerivAt_binaryCommonHeadSlope hd' hn hm hrows ht).continuousAt.continuousWithinAt) ?_
  rw [interior_Ici]
  intro β hβ
  have hβ' : 0 < β := hβ
  rw [(hasDerivAt_binaryCommonHeadSlope hd' hn hm hrows hβ'.le).deriv]
  have hV : 0 < binaryGaussianVariance β d (n-∑ v, m v) := by
    have h := binaryGaussianVariance_lower_cutoff (D := 1) (L := 1) (B := β) hβ'
      (by norm_num) (by exact_mod_cast (show 1 ≤ d from hd₀)) (show 1 ≤ n-∑ v, m v from hq)
      (by norm_num)
    norm_num at h
    exact (by positivity : 0 < (Real.cosh β^3)⁻¹*(1/12 : ℝ)).trans_le h
  exact hV.trans_le (binaryCommonHeadLog_variance_lower_positive hd hm hrows hβ')

/-- The actual positive saddle exists uniquely below an explicit
upper tilt whenever its deficit is bounded by the Gaussian and
positive-color Bose estimate there. -/
theorem binaryCommonHeadSaddle_exists_unique {K d n i j : ℕ} (hd : 3*K ≤ d) (hn : K ≤ n)
    (hd₀ : 0 < d) {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j)
    (hq : 0 < n-∑ v, m v) {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    {u b : ℝ} (hu : 0 < u) (hb : 0 < b)
    (hδ : 2/b^2+(K : ℝ)/b < binaryCommonHeadTop d n m rows-u) :
    ∃! β : ℝ, 0 < β ∧ β < b ∧ binaryCommonHeadSlope d n m rows β = u := by
  let f := binaryCommonHeadSlope d n m rows
  have hf0 : f 0 = 0 := by
    unfold f binaryCommonHeadSlope
    rw [Complex.ofReal_zero,binaryCommonHeadLog_first_at_zero,Complex.zero_re]
  have hfb : u < f b := by
    have h := binaryCommonHead_deficit_upper (n := n) hd hm hrows hb
    unfold f binaryCommonHeadSlope
    linarith only [h,hδ]
  have hC : ContinuousOn f (Icc 0 b) := fun t ht ↦
    (hasDerivAt_binaryCommonHeadSlope (by omega : 2*K ≤ d) hn hm hrows ht.1).continuousAt.continuousWithinAt
  have hu' : u ∈ Icc (f 0) (f b) := ⟨by rw [hf0]; exact hu.le,hfb.le⟩
  obtain ⟨β,hβ,hf⟩ := intermediate_value_Icc hb.le hC hu'
  have hβpos : 0 < β := by
    by_contra! hneg
    have he : β = 0 := le_antisymm hneg hβ.1
    rw [he,hf0] at hf
    exact hu.ne' hf.symm
  have hβmax : β < b := by
    by_contra! hneg
    have he : β = b := le_antisymm hβ.2 hneg
    rw [he] at hf
    exact hfb.ne hf.symm
  refine ⟨β,⟨hβpos,hβmax,hf⟩,?_⟩
  intro γ hγ
  exact (binaryCommonHeadSlope_strictMonoOn hd hn hd₀ hm hq hrows).injOn hγ.1.le hβpos.le
    (hγ.2.2.trans hf.symm)

/-- The positive colors only increase the deficit below the highest
head exponent. -/
theorem binaryCommonHead_deficit_ge_gaussian {K d n i j : ℕ} (hd : 3*K ≤ d)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j) {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) {β : ℝ} (hβ : 0 < β) :
    let q := n-∑ v, m v
    (d : ℝ)*q/2-binaryGaussianSlope β d q ≤
      binaryCommonHeadTop d n m rows-binaryCommonHeadSlope d n m rows β := by
  intro q
  unfold binaryCommonHeadSlope binaryCommonHeadTop
  rw [binaryCommonHeadLog_slope_positive hd hm hrows hβ,Finset.sum_sub_distrib]
  have hsum : 0 ≤ ∑ s : BinaryCommonCells rows,
      (binaryBose β (binaryCommonHook s)-binaryBose β (binaryCommonContent d s)) := by
    apply Finset.sum_nonneg
    intro s _
    have hle : binaryCommonHook s ≤ binaryCommonContent d s := binaryCommonContent_ge_hook hd hm hrows s
    have hH : 0 < binaryCommonHook s := binaryHookLength_pos s.2.2.isLt
    have hC : 0 < binaryCommonContent d s := hH.trans_le hle
    exact sub_nonneg.mpr (binaryBose_antitoneOn hβ
      (show (binaryCommonHook s : ℝ) ∈ Ioi (0 : ℝ) from mem_Ioi.mpr (by exact_mod_cast hH))
      (show (binaryCommonContent d s : ℝ) ∈ Ioi (0 : ℝ) from mem_Ioi.mpr (by exact_mod_cast hC))
      (show (binaryCommonHook s : ℝ) ≤ binaryCommonContent d s by exact_mod_cast hle))
  change (d : ℝ)*q/2-binaryGaussianSlope β d q ≤
    ((d : ℝ)*q/2 + ∑ s : BinaryCommonCells rows, ((binaryCommonContent d s : ℝ)-binaryCommonHook s)/2) -
    (binaryGaussianSlope β d q + ((∑ s : BinaryCommonCells rows,
      ((binaryCommonContent d s : ℝ)-binaryCommonHook s)/2) -
      (∑ s : BinaryCommonCells rows, (binaryBose β (binaryCommonHook s)-binaryBose β (binaryCommonContent d s)))))
  linarith only [hsum]

/-- A lower cutoff for the admissible saddle tilt follows from the
low-slot Gaussian deficit on the unbounded binary scale. -/
theorem binaryCommonHeadSaddle_lower_cutoff {K d n i j : ℕ} (hd : 3*K ≤ d) (hn : K ≤ n)
    (hd₀ : 0 < d) {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j)
    (hq : 0 < n-∑ v, m v) {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    {β t u : ℝ} {L : ℕ} (hβ : 0 < β) (ht : 0 < t) (hs : binaryCommonHeadSlope d n m rows β = u)
    (hL : L ≤ n-∑ v, m v) (htL : t*(L : ℝ) ≤ 1) (htd : 4 ≤ t*(d : ℝ))
    (hgap : binaryCommonHeadTop d n m rows-u < (L : ℝ)*Real.exp (-1)/(2*t)) : t < β := by
  have hlower := (binaryGaussianDeficit_lower_cutoff ht hL htL htd).trans
    (binaryCommonHead_deficit_ge_gaussian hd hm hrows (n := n) ht)
  have he : binaryCommonHeadSlope d n m rows t < u := by linarith only [hlower,hgap]
  by_contra! hle
  have hg := (binaryCommonHeadSlope_strictMonoOn hd hn hd₀ hm hq hrows).monotoneOn hβ.le ht.le hle
  linarith only [he,hg,hs]

/-- On a bounded binary scale, the true tilted slope grows at most
linearly from zero with a coefficient of order nR². -/
theorem binaryCommonHeadSlope_upper_compact :
    ∃ C : ℝ, 0 < C ∧ ∀ {K d n i j : ℕ}, 2*K ≤ d → K ≤ n →
      ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ {rows : BinarySmallShapes K}, rows ∈ binarySmallShapeSet m →
      ∀ {β R : ℝ}, 0 ≤ β → 0 < R → ((d+n+K : ℕ) : ℝ) ≤ R →
      binaryCommonHeadSlope d n m rows β ≤ C*n*R^2*β := by
  obtain ⟨η,C,hη,hC,h⟩ := binaryCommonHeadLog_derivatives_bounded (Or.inl rfl : (2 : ℕ) = 2 ∨ 2 = 3)
  refine ⟨C,hC,?_⟩
  intro K d n i j hd hn m hm rows hrows β R hβ hR hN
  let f := binaryCommonHeadSlope d n m rows
  let L := binaryCommonHeadLog d n m rows
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) β) :
      HasDerivAt f (iteratedDeriv 2 L (t : ℂ)).re t :=
    hasDerivAt_binaryCommonHeadSlope hd hn hm hrows ht.1
  have hB (t : ℝ) (ht : t ∈ Icc (0 : ℝ) β) : ‖(iteratedDeriv 2 L (t : ℂ)).re‖ ≤ C*n*R^2 := by
    rw [Real.norm_eq_abs]
    have hh := (h hd hn hm hrows (θ := 0) ht.1 hR (by simpa only [abs_zero,mul_zero] using hη.le)
      (Or.inl hN)).2.2
    have hNorm : ‖iteratedDeriv 2 L (t : ℂ)‖ ≤ C*n*R^2 := by
      simpa only [binaryVerticalPoint,Complex.ofReal_zero,zero_mul,add_zero] using hh
    exact (Complex.abs_re_le_norm _).trans hNorm
  have h0 : f 0 = 0 := by
    unfold f binaryCommonHeadSlope
    rw [Complex.ofReal_zero,binaryCommonHeadLog_first_at_zero,Complex.zero_re]
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hF t ht).hasDerivWithinAt) hB (convex_Icc (0 : ℝ) β)
    (left_mem_Icc.mpr hβ) (right_mem_Icc.mpr hβ)
  exact (le_abs_self _).trans (by
    simpa only [h0,sub_zero,Real.norm_eq_abs,abs_of_nonneg hβ] using hh)

end Foulkes.FixedScale
