import Foulkes.FixedScale.BinaryDisplacementGrowth
import Foulkes.FixedScale.BinaryPairedLocalUpper
import Foulkes.FixedScale.BinaryPieriTailCoefficients

open scoped BigOperators

namespace Foulkes.FixedScale

/-- The exponential deficit in the principal lower bound dominates
half of the capped log-ratio weight used for the other terms. -/
theorem binary_capped_deficit_le {t : ℝ} (ht : 0 ≤ t) :
    min 1 t ≤ 2*(1-Real.exp (-t)) := by
  have hs : 0 < 1+t := by positivity
  have he : Real.exp (-t)*(1+t) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (Real.exp_pos (-t)).le
    rwa [add_comm t 1,← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  have hmin : min 1 t*(1+t) ≤ 2*t := by
    rcases le_total t 1 with h | h
    · rw [min_eq_right h]
      nlinarith only [mul_nonneg ht (sub_nonneg.mpr h)]
    · rw [min_eq_left h]
      linarith only [h]
  apply (le_of_mul_le_mul_right ?_ hs)
  calc
    min 1 t*(1+t) ≤ 2*t := hmin
    _ ≤ (2*(1-Real.exp (-t)))*(1+t) := by linarith only [he]

theorem binaryCommonDisplacement_mono_updateFirst {K i j : ℕ} (hK : 0 < K)
    {m : Fin K → ℕ} {rows : BinarySmallShapes K} {σ : Fin K → ℕ}
    (hrows : rows ∈ binarySmallShapeSet m)
    (hσ : σ ∈ binaryPartitionSet K (m ⟨0,hK⟩+i+j))
    (hm : m ∈ binarySmallCountSet K i j)
    (hle : rows ⟨0,hK⟩ ≤ σ) :
    let hm' := (binaryUpdateFirst_mem hK hm hrows hσ).2
    binaryCommonDisplacement hrows ≤ binaryCommonDisplacement hm' := by
  cases K with
  | zero => omega
  | succ K =>
    intro hrows'
    have hSame (v : Fin K) : rows v.succ = binaryUpdateFirstShapes hK rows σ v.succ := by
      have hv : v.succ ≠ (⟨0,hK⟩ : Fin (K+1)) := Fin.succ_ne_zero v
      rw [binaryUpdateFirstShapes,Function.update_of_ne hv]
    have hle' : rows 0 ≤ binaryUpdateFirstShapes hK rows σ 0 := by
      rw [binaryUpdateFirstShapes]
      change rows 0 ≤ Function.update rows (⟨0,hK⟩ : Fin (K+1)) σ ⟨0,hK⟩
      rwa [Function.update_self]
    exact binaryCommonDisplacement_mono_firstColor hrows hrows' hSame hle'

/-- Adding the cross-factor boxes to the first color of a long term
can only increase its capped displacement weight. -/
theorem binaryLocalDisplacementWeight_mono_updateFirst {K a b i j : ℕ} (hK : 0 < K)
    {m : Fin K → ℕ} {rows : BinarySmallShapes K} {σ : Fin K → ℕ}
    (hrows : rows ∈ binarySmallShapeSet m)
    (hσ : σ ∈ binaryPartitionSet K (m ⟨0,hK⟩+i+j))
    (hm : m ∈ binarySmallCountSet K i j)
    (hlong : 9*K ≤ 10*(∑ v, m v)) (hle : rows ⟨0,hK⟩ ≤ σ)
    {β : ℝ} (hδ : 0 ≤ binaryReferenceSlope β a b) :
    let hm' := (binaryUpdateFirst_mem hK hm hrows hσ).2
    binaryLocalDisplacementWeight a b β hrows ≤ binaryLocalDisplacementWeight a b β hm' := by
  intro hrows'
  have hlong' : 9*K ≤ 10*(∑ v, binaryUpdateFirstCounts hK m (i+j) v) := by
    rw [binaryUpdateFirstCounts_total]
    omega
  have hJ := binaryCommonDisplacement_mono_updateFirst hK hrows hσ hm hle
  rw [binaryLocalDisplacementWeight,ite_eq_left hlong,binaryLocalDisplacementWeight,ite_eq_left hlong']
  exact min_le_min_left 1 (mul_le_mul_of_nonneg_left hJ hδ)

theorem binaryLocalDisplacementWeight_long_pos {K a b : ℕ} {m : Fin K → ℕ}
    {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    (hlong : 9*K ≤ 10*(∑ v, m v)) (hJ : 0 < binaryCommonDisplacement hrows)
    {β : ℝ} (hδ : 0 < binaryReferenceSlope β a b) :
    0 < binaryLocalDisplacementWeight a b β hrows := by
  rw [binaryLocalDisplacementWeight,ite_eq_left hlong]
  exact lt_min (by norm_num) (mul_pos hδ hJ)

/-- The weight of any short term is at most (K^2) times the weight
of a long principal term with strictly positive displacement. -/
theorem binaryLocalDisplacementWeight_short_le {K a b : ℕ} (hK : 0 < K)
    {m m' : Fin K → ℕ} {rows rows' : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) (hrows' : rows' ∈ binarySmallShapeSet m')
    (hshort : 10*(∑ v, m v) < 9*K) (hlong : 9*K ≤ 10*(∑ v, m' v))
    (hJ : 0 < binaryCommonDisplacement hrows') {β : ℝ} (hδ : 0 ≤ binaryReferenceSlope β a b) :
    binaryLocalDisplacementWeight a b β hrows ≤ (K : ℝ)^2*binaryLocalDisplacementWeight a b β hrows' := by
  let t := binaryReferenceSlope β a b
  have hJ' := binaryCommonDisplacement_one_le_of_pos hrows' hJ
  have hprod : t ≤ t*binaryCommonDisplacement hrows' := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hJ' hδ
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK2 : (1 : ℝ) ≤ (K : ℝ)^2 := by nlinarith only [hK',sq_nonneg ((K : ℝ)-1)]
  rw [binaryLocalDisplacementWeight,ite_eq_right (not_le.mpr hshort),binaryLocalDisplacementWeight,ite_eq_left hlong]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (min_le_min_left 1 hprod) (sq_nonneg _))
  change min 1 (t*(K : ℝ)^2) ≤ (K : ℝ)^2*min 1 t
  rcases le_total t 1 with ht | ht
  · rw [min_eq_right ht,mul_comm ((K : ℝ)^2)]
    exact min_le_right _ _
  · rw [min_eq_left ht,mul_one]
    exact (min_le_left _ _).trans hK2

end Foulkes.FixedScale
