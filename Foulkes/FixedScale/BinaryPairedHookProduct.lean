import Foulkes.FixedScale.BinaryActualMatching
import Foulkes.FixedScale.BinaryLocalKernel

open Foulkes.Finite Filter Topology
open scoped BigOperators

namespace Foulkes.FixedScale

noncomputable def binaryCommonComplexHookProduct {K : ℕ} (d n : ℕ)
    (m : Fin K → ℕ) (rows : BinarySmallShapes K) (z : ℂ) : ℂ :=
  binaryComplexGaussianFactor d (n-∑ v, m v) z *
    ∏ s : BinaryCommonCells rows,
      binaryComplexQuantum z (d-(s.1.val+1)-s.2.1.val+s.2.2.val+1) /
        binaryComplexQuantum z (binaryHookLength (rows s.1) s.2.1 s.2.2.val)

theorem binaryCommonGroupedHeadFactor_eq_complexHookProduct {K d n : ℕ} (hd : 2*K ≤ d)
    {m : Fin K → ℕ} {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    {β θ : ℝ} (hβ : 0 < β) :
    binaryGroupedHeadFactor (binaryHeadOnContour β θ)
      (binaryExtendCounts d n m) (binaryExtendShapes d rows) =
    binaryCommonComplexHookProduct d n m rows (binaryVerticalPoint β θ) := by
  let l := binaryExtendShapes d rows
  let z := binaryVerticalPoint β θ
  have hl : l ∈ binaryCauchyShapes (binaryExtendCounts d n m) := binaryExtendShapes_mem hd hrows
  unfold binaryGroupedHeadFactor binaryCommonComplexHookProduct
  rw [← binaryComplexGaussianFactor_eq_contour]
  congr 1
  change (∏ v : Fin d, binaryColorSchurFactor d v.succ.val (l v) β θ) = _
  have hs (v : Fin d) : binaryColorSchurFactor d v.succ.val (l v) β θ =
      ∏ i : Fin (d-v.succ.val+1), ∏ c : Fin (binaryUnshiftPartition (l v) i),
        binaryComplexQuantum z (d-(v.val+1)-i.val+c.val+1) /
          binaryComplexQuantum z (binaryHookLength (binaryUnshiftPartition (l v)) i c.val) := by
    rw [binaryColorSchurFactor_of_cauchy_shape (Fintype.mem_piFinset.mp hl v) hβ]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have he (c : ℕ) : binaryHookContent i c = d-(v.val+1)-i.val+c+1 := by
      unfold binaryHookContent weightStaircase
      simp only [Fin.val_succ,Nat.add_sub_cancel]
    simp_rw [he]
    exact (Fin.prod_univ_eq_prod_range
      (fun c ↦ binaryComplexQuantum z (d-(v.val+1)-i.val+c+1) /
        binaryComplexQuantum z (binaryHookLength (binaryUnshiftPartition (l v)) i c)) _).symm
  simp_rw [hs]
  have h := binaryGroupedCells_prod_eq_common hd rows
    (fun v i c H ↦ binaryComplexQuantum z (d-(v+1)-i+c+1)/binaryComplexQuantum z H)
  rw [Fintype.prod_sigma] at h
  simp_rw [Fintype.prod_sigma] at h
  simp_rw [Fintype.prod_sigma]
  exact h

private theorem continuous_binaryComplexQuantum (t : ℕ) : Continuous (fun z ↦ binaryComplexQuantum z t) := by
  have hS : Continuous normalizedSinh :=
    continuous_iff_continuousAt.mpr fun z ↦ (analyticAt_normalizedSinh z).continuousAt
  unfold binaryComplexQuantum
  fun_prop

theorem continuous_binaryGroupedHeadFactor_tilt {d : ℕ} (m : Fin (d+1) → ℕ)
    (l : binaryPositiveColorExponents d) (θ : ℝ) :
    Continuous (fun β ↦ binaryGroupedHeadFactor (binaryHeadOnContour β θ) m l) := by
  unfold binaryGroupedHeadFactor
  have hx (i : Fin 2) : Continuous (fun β ↦ binaryHeadOnContour β θ i) := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [binaryHeadOnContour,Fin.cons_zero]
      fun_prop
    · simp only [binaryHeadOnContour,Fin.cons_succ]
      fun_prop
  have hComplete : Continuous (fun β ↦
      completeWeight (complexInnerWeight (d := d) (binaryHeadOnContour β θ)) (m 0)) := by
    simp_rw [completeWeight_eq_sum_piAntidiag]
    apply continuous_finsetSum
    intro n _
    apply continuous_finsetProd
    intro a _
    exact (continuous_finsetProd _ fun i _ ↦ (hx i).pow _).pow _
  refine hComplete.mul (continuous_finsetProd _ (fun v _ ↦ ?_))
  exact continuous_schurBranchValue_on _ _ (fun i ↦ ((hx 0).pow _).mul
    (((hx 1).div (hx 0) (fun β ↦ binaryHeadOnContour_ne_zero β θ 0)).pow _))

/-- The true common head factors remain equal to their normalized
hook products on the zero-tilt inner arc. -/
theorem binaryCommonGroupedHeadFactor_eq_complexHookProduct_closed {K d n : ℕ} (hd : 2*K ≤ d)
    {m : Fin K → ℕ} {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    {β θ : ℝ} (hβ : 0 ≤ β)
    (hden : ∀ s : BinaryCommonCells rows, binaryComplexQuantum (binaryVerticalPoint β θ)
      (binaryHookLength (rows s.1) s.2.1 s.2.2.val) ≠ 0) :
    binaryGroupedHeadFactor (binaryHeadOnContour β θ)
      (binaryExtendCounts d n m) (binaryExtendShapes d rows) =
    binaryCommonComplexHookProduct d n m rows (binaryVerticalPoint β θ) := by
  let G (b : ℝ) := binaryGroupedHeadFactor (binaryHeadOnContour b θ)
    (binaryExtendCounts d n m) (binaryExtendShapes d rows)
  let P (b : ℝ) := binaryCommonComplexHookProduct d n m rows (binaryVerticalPoint b θ)
  have hG : Continuous G := continuous_binaryGroupedHeadFactor_tilt _ _ θ
  have hz : Continuous (fun b ↦ binaryVerticalPoint b θ) := by unfold binaryVerticalPoint; fun_prop
  have hG0 : Continuous (fun z ↦ binaryComplexGaussianFactor d (n-∑ v, m v) z) := by
    unfold binaryComplexGaussianFactor geometricComplete
    simp_rw [completeWeight_eq_sum_piAntidiag]
    fun_prop
  have hP : ContinuousAt P β := by
    unfold P binaryCommonComplexHookProduct
    apply (hG0.comp hz).continuousAt.mul
    apply tendsto_finsetProd
    intro s _
    exact (((continuous_binaryComplexQuantum _).comp hz).continuousAt.div
      ((continuous_binaryComplexQuantum _).comp hz).continuousAt (hden s)).tendsto
  let f (t : ℝ) := β+t
  have hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 β) := by
    have ht : Tendsto f (𝓝 (0 : ℝ)) (𝓝 β) := by
      have hc : Continuous f := by unfold f; fun_prop
      simpa only [f,add_zero] using (hc.continuousAt (x := 0)).tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  have he : G ∘ f =ᶠ[𝓝[>] (0 : ℝ)] P ∘ f := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact binaryCommonGroupedHeadFactor_eq_complexHookProduct hd hrows
      (add_pos_of_nonneg_of_pos hβ ht)
  exact tendsto_nhds_unique (hG.continuousAt.tendsto.comp hf) ((hP.tendsto.comp hf).congr' he.symm)

end Foulkes.FixedScale
