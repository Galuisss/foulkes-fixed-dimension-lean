import Foulkes.FixedScale.BinaryMatchedError

open Set
open scoped BigOperators

namespace Foulkes.FixedScale

/-- When the total matched displacement vanishes, each matched
pair cancels on the entire contour. -/
theorem binaryCommonHeadValue_eq_of_displacement_eq_zero {K a b i j : ℕ}
    (hK : 0 < K) (ha : 2*K ≤ a) (hab : a ≤ b)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j)
    {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    (hlong : 9*K ≤ 10*(∑ v, m v)) (hJ : binaryCommonDisplacement hrows = 0)
    {β : ℝ} (hβ : 0 ≤ β) (θ : ℝ) :
    binaryCommonHeadValue a b m rows β θ = binaryCommonHeadValue b a m rows β θ := by
  have hpoint (s : BinaryCommonCells rows) : ((binaryCommonRowMajor hrows s).val : ℝ) = binaryCommonCellShift s :=
    sub_eq_zero.mp (congrFun ((Fintype.sum_eq_zero_iff_of_nonneg
      (fun t ↦ sub_nonneg.mpr (binaryCommonRowMajor_shift_le hK hm hrows hlong t).1)).1 hJ) s)
  have hlog (z : ℂ) : binaryCommonLocalLogRatio a b m rows z = 0 := by
    unfold binaryCommonLocalLogRatio
    rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ binaryLocalShiftLog z a b (-(j : ℝ))),
      ← Equiv.sum_comp (binaryCommonRowMajor hrows)
        (fun t ↦ binaryLocalShiftLog z a b (-(t.val : ℝ)))]
    exact sub_eq_zero.mpr (Finset.sum_congr rfl (fun s _ ↦ by rw [hpoint s]))
  have hsum : (∑ v, m v) ≤ a := (binaryWeightedCounts_ge_total m).trans (by
    have hs := (Finset.mem_filter.mp hm).2
    omega)
  have he : EqOn (fun t ↦ binaryCommonHeadValue a b m rows t θ)
      (fun t ↦ binaryCommonHeadValue b a m rows t θ) (Ioi (0 : ℝ)) := by
    intro t ht
    have ht' : 0 < t := ht
    have hz : 0 < (binaryVerticalPoint t θ).re := by
      simpa [binaryVerticalPoint,Complex.mul_re] using ht'
    change binaryCommonHeadValue a b m rows t θ = binaryCommonHeadValue b a m rows t θ
    unfold binaryCommonHeadValue
    rw [binaryCommonGroupedHeadFactor_eq_complexHookProduct ha hrows ht',
      binaryCommonGroupedHeadFactor_eq_complexHookProduct (ha.trans hab) hrows ht',
      binaryCommonComplexHookProduct_eq_mul_exp_ratio ha hab m rows hsum hz,hlog,Complex.exp_zero,mul_one]
  exact he.closure (continuous_binaryGroupedHeadFactor_tilt _ _ _)
    (continuous_binaryGroupedHeadFactor_tilt _ _ _) (by rw [closure_Ioi]; exact hβ)

/-- The matched Fourier coefficient vanishes at every nonnegative
tilt when the displacement is zero. -/
theorem binaryPairedContourIntegral_eq_zero_of_displacement_eq_zero {K a b i j : ℕ}
    (hK : 0 < K) (ha : 2*K ≤ a) (hab : a ≤ b)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j)
    {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    (hlong : 9*K ≤ 10*(∑ v, m v)) (hJ : binaryCommonDisplacement hrows = 0)
    {β : ℝ} (hβ : 0 ≤ β) (u : ℝ) :
    binaryPairedContourIntegral a b m rows u β = 0 := by
  unfold binaryPairedContourIntegral binaryContourIntegral
  have hzero (θ : ℝ) :
      binaryGroupedHeadFactor (binaryHeadOnContour β θ) (binaryExtendCounts a b m) (binaryExtendShapes a rows) -
      binaryGroupedHeadFactor (binaryHeadOnContour β θ) (binaryExtendCounts b a m) (binaryExtendShapes b rows) = 0 :=
    sub_eq_zero.mpr (binaryCommonHeadValue_eq_of_displacement_eq_zero hK ha hab hm hrows hlong hJ hβ θ)
  simp only [hzero,mul_zero,zero_mul,intervalIntegral.integral_zero,smul_zero]

end Foulkes.FixedScale
