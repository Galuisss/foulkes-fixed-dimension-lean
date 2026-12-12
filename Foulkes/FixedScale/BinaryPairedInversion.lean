import Foulkes.FixedScale.BinaryCommonShapes
import Foulkes.FixedScale.BinaryContourTerms

open Foulkes.Finite MvPolynomial MeasureTheory Filter Topology
open scoped BigOperators Real

namespace Foulkes.FixedScale

private theorem prod_extend_one_fin {R : Type*} [CommMonoid R] {K d : ℕ}
    (hKd : K ≤ d) (f : Fin K → R) :
    (∏ v : Fin d, if h : v.val < K then f ⟨v.val,h⟩ else 1) = ∏ v : Fin K, f v := by
  classical
  let S := Finset.univ.filter (fun v : Fin d ↦ v.val < K)
  have he : (∏ v : Fin d, if h : v.val < K then f ⟨v.val,h⟩ else 1) =
      ∏ v ∈ S, if h : v.val < K then f ⟨v.val,h⟩ else 1 := by
    symm
    apply Finset.prod_subset (Finset.subset_univ S)
    intro v hv hS
    have hnot : ¬ v.val < K := fun h ↦ hS (Finset.mem_filter.mpr ⟨hv,h⟩)
    simp [hnot]
  rw [he]
  refine Finset.prod_bij (fun v hv ↦ ⟨v.val,(Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_ ?_
  · intro v hv
    exact Finset.mem_univ _
  · intro a ha b hb h
    exact Fin.ext (congrArg (fun x : Fin K ↦ x.val) h)
  · intro b _
    exact ⟨Fin.castLE hKd b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
  · intro a ha
    rw [dite_eq_left (Finset.mem_filter.mp ha).2]

noncomputable def binaryCommonTailFactor {r K : ℕ} (i j : ℕ) (rows : BinarySmallShapes K) :
    TailPolynomial r :=
  binaryTailAlternant r * MvPolynomial.esymm (Fin r) ℂ i * MvPolynomial.esymm (Fin r) ℂ j *
    ∏ v : Fin K, binaryTailCauchyCoefficient (v := v.val+1) (binaryShiftedPartition (rows v))

noncomputable def binaryCommonTailCoefficient {r K : ℕ} (tail : Fin r → ℕ)
    (i j : ℕ) (rows : BinarySmallShapes K) : ℂ :=
  (binaryCommonTailFactor i j rows).coeff (stripExponent (fun a ↦ tail a + weightStaircase r a))

theorem binaryGroupedTailFactor_eq_common {r K d : ℕ} (hd : 2*K ≤ d)
    (i j : ℕ) (rows : BinarySmallShapes K) :
    binaryGroupedTailFactor (r := r) i j (binaryExtendShapes d rows) =
      binaryCommonTailFactor i j rows := by
  unfold binaryGroupedTailFactor binaryCommonTailFactor
  congr 1
  have he (v : Fin d) :
      binaryTailCauchyCoefficient (r := r) (v := v.succ.val) (binaryExtendShapes d rows v) =
        if h : v.val < K then
          binaryTailCauchyCoefficient (v := v.val+1) (binaryShiftedPartition (rows ⟨v.val,h⟩))
        else 1 := by
    unfold binaryExtendShapes
    split_ifs with hv
    · exact binaryPadPartitionTo_tail_coefficient (by
        have h := v.isLt
        change K ≤ d-(v.val+1)+1
        omega) _
    · rw [show binaryShiftedPartition (fun _ : Fin (d-v.succ.val+1) ↦ 0) =
        weightStaircase (d-v.succ.val+1) by funext i; exact Nat.zero_add _]
      exact binaryTailCauchyCoefficient_staircase
  simp_rw [he]
  exact prod_extend_one_fin (show K ≤ d by omega)
    (fun v ↦ binaryTailCauchyCoefficient (v := v.val+1) (binaryShiftedPartition (rows v)))

theorem binaryGroupedTailCoefficient_eq_common {r K d : ℕ} (hd : 2*K ≤ d)
    (tail : Fin r → ℕ) (i j : ℕ) (rows : BinarySmallShapes K) :
    binaryGroupedTailCoefficient tail i j (binaryExtendShapes d rows) =
      binaryCommonTailCoefficient tail i j rows := by
  rw [binaryGroupedTailCoefficient,binaryCommonTailCoefficient,binaryGroupedTailFactor_eq_common hd]

noncomputable def binaryCommonGroupedContourIntegral {K : ℕ} (d n : ℕ) (m : Fin K → ℕ)
    (rows : BinarySmallShapes K) (u β : ℝ) : ℂ :=
  binaryGroupedContourIntegral (binaryExtendCounts d n m) (binaryExtendShapes d rows) u β

/-- A common finite set of positive colors and partitions works for the
actual Schur coefficient at every degree satisfying the size cutoff. -/
theorem schurMultiplicity_eq_binary_common_grouped_inversion {r K : ℕ}
    (n d : ℕ) (shape : Fin (r+2) → ℕ) (hsize : ∑ h, shape h = d*n)
    (hK : ∑ h : Fin r, shape h.succ.succ = K) (hd : 2*K ≤ d) (hn : K ≤ n) (β : ℝ) :
    (OAI.Problem346.FiniteCharacter.schurMultiplicity n d shape : ℂ) =
      ∑ i ∈ Finset.range (r+1), ∑ j ∈ Finset.range (r+1),
        ∑ m ∈ binarySmallCountSet K i j, ∑ rows ∈ binarySmallShapeSet m,
          (-1 : ℂ)^(i+j)*binaryCommonTailCoefficient (fun h ↦ shape h.succ.succ) i j rows*
            binaryCommonGroupedContourIntegral d n m rows
              (binaryShiftedFrequency (binarySchurFrequency shape) i j) β := by
  classical
  rw [schurMultiplicity_eq_binary_grouped_inversion n d shape hsize β, hK, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_filter]
  change (∑ m ∈ binaryFullCountSet d n K i j,
    ∑ l ∈ binaryCauchyShapes m, _) = _
  rw [binaryCounts_sum_reindex (show K ≤ d by omega) hn]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [binaryShapes_sum_reindex hd hm]
  refine Finset.sum_congr rfl fun rows _ ↦ ?_
  rw [binaryGroupedTailCoefficient_eq_common hd]
  rfl

theorem binaryCommonGroupedContourIntegral_independent_of_tilt {r K d n : ℕ}
    (shape : Fin (r+2) → ℕ) (hsize : (∑ h, shape h) = d*n)
    (hK : ∑ h : Fin r, shape h.succ.succ = K) (hd : 2*K ≤ d) (hn : K ≤ n)
    {i j : ℕ} {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j)
    {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m) (β γ : ℝ) :
    binaryCommonGroupedContourIntegral d n m rows
      (binaryShiftedFrequency (binarySchurFrequency shape) i j) β =
    binaryCommonGroupedContourIntegral d n m rows
      (binaryShiftedFrequency (binarySchurFrequency shape) i j) γ := by
  have hb := Finset.mem_filter.mp (binaryExtendCounts_mem (show K ≤ d by omega) hn hm)
  exact binaryGroupedContourIntegral_independent_of_tilt shape hsize hb.1
    (binaryExtendShapes_mem hd hrows) i j (hb.2.trans hK.symm) β γ

noncomputable def binaryPairedContourIntegral {K : ℕ} (a b : ℕ) (m : Fin K → ℕ)
    (rows : BinarySmallShapes K) (u β : ℝ) : ℂ :=
  binaryContourIntegral (fun θ ↦ 2*Complex.sinh (binaryVerticalPoint β θ/2) *
    (binaryGroupedHeadFactor (binaryHeadOnContour β θ)
      (binaryExtendCounts a b m) (binaryExtendShapes a rows) -
      binaryGroupedHeadFactor (binaryHeadOnContour β θ)
        (binaryExtendCounts b a m) (binaryExtendShapes b rows)) *
    Complex.exp (-(u : ℂ)*binaryVerticalPoint β θ))

theorem binaryPairedContourIntegral_eq_sub {K : ℕ} (a b : ℕ) (m : Fin K → ℕ)
    (rows : BinarySmallShapes K) (u β : ℝ) :
    binaryPairedContourIntegral a b m rows u β =
      binaryCommonGroupedContourIntegral a b m rows u β -
      binaryCommonGroupedContourIntegral b a m rows u β := by
  have ht := continuous_binaryGroupedContourIntegrand (binaryExtendCounts a b m)
    (binaryExtendShapes a rows) u β
  have hs := continuous_binaryGroupedContourIntegrand (binaryExtendCounts b a m)
    (binaryExtendShapes b rows) u β
  unfold binaryPairedContourIntegral binaryCommonGroupedContourIntegral binaryGroupedContourIntegral
    binaryContourIntegral
  rw [← smul_sub, ← intervalIntegral.integral_sub (ht.intervalIntegrable (-Real.pi) Real.pi)
    (hs.intervalIntegrable (-Real.pi) Real.pi)]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  simp only [binaryGroupedContourIntegrand,mul_sub,sub_mul]

/-- The actual multiplicity difference is a finite sum of the matched
one-angle differences, each on a separately chosen real contour. -/
theorem Configuration.multiplicity_difference_eq_paired_grouped_inversion {r : ℕ}
    (x : Configuration r) (ha : 2*x.tail ≤ x.a)
    (β : ℕ → ℕ → (Fin x.tail → ℕ) → BinarySmallShapes x.tail → ℝ) :
    (↑(x.targetMultiplicity-x.sourceMultiplicity) : ℂ) =
      ∑ i ∈ Finset.range (r+2), ∑ j ∈ Finset.range (r+2),
        ∑ m ∈ binarySmallCountSet x.tail i j, ∑ rows ∈ binarySmallShapeSet m,
          (-1 : ℂ)^(i+j)*binaryCommonTailCoefficient (fun h : Fin (r+1) ↦ x.rows h.succ.succ) i j rows*
            binaryPairedContourIntegral x.a x.b m rows
              (binaryShiftedFrequency (binarySchurFrequency x.rows) i j) (β i j m rows) := by
  have hK : ∑ h : Fin (r+1), x.rows h.succ.succ = x.tail := rfl
  have hb := ha.trans x.a_le_b
  have tha : x.tail ≤ x.a := by omega
  have thb := tha.trans x.a_le_b
  have ht := schurMultiplicity_eq_binary_common_grouped_inversion x.b x.a x.rows x.size hK ha thb 0
  have hs := schurMultiplicity_eq_binary_common_grouped_inversion x.a x.b x.rows
    (x.size.trans (Nat.mul_comm _ _)) hK hb tha 0
  rw [Complex.ofReal_sub, Configuration.targetMultiplicity, Configuration.sourceMultiplicity,
    Complex.ofReal_intCast, Complex.ofReal_intCast, ht,hs]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun rows hrows ↦ ?_
  rw [binaryPairedContourIntegral_eq_sub,
    binaryCommonGroupedContourIntegral_independent_of_tilt x.rows x.size hK ha thb hm hrows 0 (β i j m rows),
    binaryCommonGroupedContourIntegral_independent_of_tilt x.rows (x.size.trans (Nat.mul_comm _ _))
      hK hb tha hm hrows 0 (β i j m rows)]

theorem eventually_binary_grouping_cutoff {r : ℕ} (s : CaseSequence r)
    (hn : ∀ t, (s t).Normal)
    (htail : Tendsto (fun t ↦ ((s t).tail : ℝ) / Real.sqrt (s t).m) atTop (𝓝 0)) :
    ∀ᶠ t in atTop, 2*(s t).tail ≤ (s t).a := by
  filter_upwards [htail.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2))] with t ht
  let x := s t
  have hm : 0 < x.m := x.a_pos.trans (hn t).1
  have hM := Real.sqrt_pos.mpr hm
  have ht' : (x.tail : ℝ) < Real.sqrt x.m/2 := by
    have h := (div_lt_iff₀ hM).mp ht
    linarith only [h]
  have ht₀ : 0 ≤ (x.tail : ℝ) := by positivity
  have hsq := (sq_le_sq₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht₀) hM.le).2
    (show 2*(x.tail : ℝ) ≤ Real.sqrt x.m by linarith only [ht'])
  rw [Real.sq_sqrt hm.le] at hsq
  have hb : (x.b : ℝ) ≤ x.a+x.tail := by
    have hb' : x.b ≤ x.a+x.tail := by
      have h := (hn t).2.2.2
      have := x.a_le_b
      change x.b - x.a ≤ x.tail at h
      omega
    exact_mod_cast hb'
  change 2*x.tail ≤ x.a
  by_contra! ha
  have ha' : (x.a : ℝ) < 2*(x.tail : ℝ) := by exact_mod_cast ha
  have hmul := mul_le_mul ha'.le (by linarith only [hb,ha'] : (x.b : ℝ) ≤ 3*(x.tail : ℝ))
    (by positivity : (0 : ℝ) ≤ x.b) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht₀)
  have hK : 0 < (x.tail : ℝ)^2 := sq_pos_of_pos (by linarith only [x.a_pos,ha'])
  nlinarith only [x.two_m_le, hsq,hmul,hK]

abbrev BinaryCommonCells {K : ℕ} (rows : BinarySmallShapes K) :=
  Σ v : Fin K, Σ i : Fin K, Fin (rows v i)

noncomputable def binaryCommonCellShift {K : ℕ} {rows : BinarySmallShapes K}
    (s : BinaryCommonCells rows) : ℝ := (s.1.val : ℝ)+s.2.1.val-s.2.2.val

noncomputable def binaryCommonCellHook {K : ℕ} {rows : BinarySmallShapes K}
    (s : BinaryCommonCells rows) : ℝ := binaryHookLength (rows s.1) s.2.1 s.2.2.val

theorem binaryCommonCellHook_pos {K : ℕ} {rows : BinarySmallShapes K}
    (s : BinaryCommonCells rows) : 0 < binaryCommonCellHook s := by
  unfold binaryCommonCellHook
  exact_mod_cast binaryHookLength_pos s.2.2.isLt

theorem binaryGroupedCells_prod_eq_common {R : Type*} [CommMonoid R] {K d : ℕ}
    (hd : 2*K ≤ d) (rows : BinarySmallShapes K) (f : ℕ → ℕ → ℕ → ℕ → R) :
    (∏ s : binaryGroupedCells (binaryExtendShapes d rows),
      f s.1.val s.2.1.val s.2.2.val
        (binaryHookLength (binaryUnshiftPartition (binaryExtendShapes d rows s.1)) s.2.1 s.2.2.val)) =
      ∏ s : BinaryCommonCells rows,
        f s.1.val s.2.1.val s.2.2.val (binaryHookLength (rows s.1) s.2.1 s.2.2.val) := by
  rw [Fintype.prod_sigma,Fintype.prod_sigma]
  simp_rw [Fintype.prod_sigma]
  have he (v : Fin d) :
      (∏ i : Fin (d-v.succ.val+1), ∏ c : Fin (binaryUnshiftPartition (binaryExtendShapes d rows v) i),
        f v.val i.val c.val
          (binaryHookLength (binaryUnshiftPartition (binaryExtendShapes d rows v)) i c.val)) =
      if hv : v.val < K then (∏ i : Fin K, ∏ c : Fin (rows ⟨v.val,hv⟩ i),
        f v.val i.val c.val (binaryHookLength (rows ⟨v.val,hv⟩) i c.val)) else 1 := by
    have hun : binaryUnshiftPartition (binaryExtendShapes d rows v) =
        if hv : v.val < K then binaryPadPartitionTo (rows ⟨v.val,hv⟩) (d-v.succ.val+1)
        else (fun _ ↦ 0) :=
      binaryUnshiftPartition_shift _
    have hconv {s : ℕ} (w : Fin s → ℕ) :
        (∏ i : Fin s, ∏ c : Fin (w i), f v.val i.val c.val (binaryHookLength w i c.val)) =
        ∏ i : Fin s, ∏ c ∈ Finset.range (w i), f v.val i.val c (binaryHookLength w i c) :=
      Finset.prod_congr rfl fun i _ ↦
        Fin.prod_univ_eq_prod_range (fun c ↦ f v.val i.val c (binaryHookLength w i c)) _
    by_cases hv : v.val < K
    · have hw : binaryUnshiftPartition (binaryExtendShapes d rows v) =
          binaryPadPartitionTo (rows ⟨v.val,hv⟩) (d-v.succ.val+1) := by rw [hun,dite_eq_left hv]
      rw [hw,dite_eq_left hv]
      have hKs : K ≤ d-v.succ.val+1 := by
        have h := v.isLt
        change K ≤ d-(v.val+1)+1
        omega
      exact (hconv _).trans ((binaryHookProduct_padTo_rows hKs
        (rows ⟨v.val,hv⟩) (f v.val)).trans (hconv _).symm)
    · have hw : binaryUnshiftPartition (binaryExtendShapes d rows v) =
          (fun _ ↦ 0) := by rw [hun,dite_eq_right hv]
      rw [hw,dite_eq_right hv, hconv]
      simp
  simp_rw [he]
  exact prod_extend_one_fin (by omega) (fun v ↦
    ∏ i : Fin K, ∏ c : Fin (rows v i), f v.val i.val c.val (binaryHookLength (rows v) i c.val))

/-- In the common index set the two actual real head factors use
literally the same hook lengths and cell shifts. -/
theorem binaryCommonGroupedHeadFactor_eq_hookProduct {K d n : ℕ} (hd : 2*K ≤ d)
    {m : Fin K → ℕ} {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    {β : ℝ} (hβ : 0 ≤ β) :
    binaryGroupedHeadFactor (binaryHeadOnContour β 0)
      (binaryExtendCounts d n m) (binaryExtendShapes d rows) =
    (binaryHookProduct β d (n-∑ v, m v)
      (binaryCommonCellShift (rows := rows)) (binaryCommonCellHook (rows := rows)) : ℂ) := by
  rw [binaryGroupedHeadFactor_eq_binaryHookProduct (binaryExtendShapes_mem hd hrows) hβ]
  apply congrArg Complex.ofReal
  unfold binaryHookProduct
  congr 1
  have he := binaryGroupedCells_prod_eq_common hd rows
    (fun v i c H ↦ binaryQuantum β ((d : ℝ)-((v : ℝ)+i-c))/binaryQuantum β (H : ℝ))
  have hshift (s : binaryGroupedCells (binaryExtendShapes d rows)) :
      binaryGroupedCellShift s = (s.1.val : ℝ)+s.2.1.val-s.2.2.val := by
    unfold binaryGroupedCellShift
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  simpa only [hshift,binaryGroupedCellHook,binaryCommonCellShift,binaryCommonCellHook] using he

theorem binaryCommonCells_card {K : ℕ} {m : Fin K → ℕ} {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) :
    Fintype.card (BinaryCommonCells rows) = ∑ v, m v := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_sigma, Fintype.card_fin]
  exact Finset.sum_congr rfl fun v _ ↦
    (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows v)).1

theorem binaryCommonGroupedHeadFactor_strict_of_matching {K a b : ℕ} (ha : 2*K ≤ a) (hab : a < b)
    {m : Fin K → ℕ} {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    (hl : (∑ v, m v) ≤ a) (τ : BinaryCommonCells rows ≃ Fin (∑ v, m v))
    (hmatch : ∀ s, binaryCommonCellShift s ≤ ((τ s).val : ℝ))
    (hJ : 0 < ∑ s, (((τ s).val : ℝ)-binaryCommonCellShift s))
    {β : ℝ} (hβ : 0 ≤ β) :
    (binaryGroupedHeadFactor (binaryHeadOnContour β 0)
      (binaryExtendCounts b a m) (binaryExtendShapes b rows)).re <
    (binaryGroupedHeadFactor (binaryHeadOnContour β 0)
      (binaryExtendCounts a b m) (binaryExtendShapes a rows)).re := by
  rw [binaryCommonGroupedHeadFactor_eq_hookProduct (ha.trans hab.le) hrows hβ,
    binaryCommonGroupedHeadFactor_eq_hookProduct ha hrows hβ]
  simp only [Complex.ofReal_re]
  exact binaryHookProduct_strict_of_matching β hl hab τ binaryCommonCellHook_pos hmatch hJ

end Foulkes.FixedScale
