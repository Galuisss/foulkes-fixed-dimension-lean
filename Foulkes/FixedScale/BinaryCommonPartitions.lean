import Foulkes.FixedScale.BinaryPadPartitions

open Foulkes.Finite
open scoped BigOperators

namespace Foulkes.FixedScale

def binaryPartitionSet (s n : ℕ) : Finset (Fin s → ℕ) :=
  (Finset.piAntidiag Finset.univ n).filter Antitone

theorem binaryPartitionSet_mem_iff {s n : ℕ} {rows : Fin s → ℕ} :
    rows ∈ binaryPartitionSet s n ↔ (∑ i, rows i) = n ∧ Antitone rows := by
  unfold binaryPartitionSet
  simp [Finset.mem_piAntidiag]

theorem binaryUnshiftPartition_shift {s : ℕ} (rows : Fin s → ℕ) :
    binaryUnshiftPartition (binaryShiftedPartition rows) = rows := by
  funext i
  exact Nat.add_sub_cancel _ _

theorem binaryShiftedPartition_mem_strict {s n : ℕ} {rows : Fin s → ℕ}
    (h : rows ∈ binaryPartitionSet s n) :
    binaryShiftedPartition rows ∈ StrictExponents s (n+∑ i, weightStaircase s i) := by
  obtain ⟨hs,ha⟩ := binaryPartitionSet_mem_iff.mp h
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_piAntidiag.mpr ⟨?_,fun _ _ ↦ Finset.mem_univ _⟩,
    binaryShiftedPartition_strictAnti ha⟩
  change (∑ i, (rows i+weightStaircase s i)) = _
  rw [Finset.sum_add_distrib, hs]

theorem binaryUnshiftPartition_mem {s n : ℕ} {l : Fin s → ℕ}
    (hl : l ∈ StrictExponents s (n+∑ i, weightStaircase s i)) :
    binaryUnshiftPartition l ∈ binaryPartitionSet s n :=
  binaryPartitionSet_mem_iff.mpr
    ⟨binaryUnshiftPartition_sum hl, binaryUnshiftPartition_antitone (Finset.mem_filter.mp hl).2⟩

def binaryPadPartitionTo {K : ℕ} (rows : Fin K → ℕ) (s : ℕ) (i : Fin s) : ℕ :=
  if h : i.val < K then rows ⟨i.val,h⟩ else 0

def binaryRestrictPartition {K s : ℕ} (hKs : K ≤ s) (rows : Fin s → ℕ) : Fin K → ℕ :=
  fun i ↦ rows (Fin.castLE hKs i)

theorem binaryPadPartitionTo_self {K : ℕ} (rows : Fin K → ℕ) :
    binaryPadPartitionTo rows K = rows := by
  funext i
  simp only [binaryPadPartitionTo,dite_eq_left i.isLt,Fin.eta]

theorem binaryPadPartitionTo_succ {K s : ℕ} (hKs : K ≤ s) (rows : Fin K → ℕ) :
    binaryPadPartitionTo rows (s+1) = Fin.snoc (binaryPadPartitionTo rows s) 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [binaryPadPartitionTo, not_lt_of_ge hKs]
  · simp only [Fin.snoc_castSucc,binaryPadPartitionTo,Fin.val_castSucc]

theorem binaryPadPartitionTo_sum {K s : ℕ} (hKs : K ≤ s) (rows : Fin K → ℕ) :
    (∑ i, binaryPadPartitionTo rows s i) = ∑ i, rows i := by
  induction s, hKs using Nat.le_induction with
  | base => rw [binaryPadPartitionTo_self]
  | succ s hs ih =>
    rw [binaryPadPartitionTo_succ hs, Fin.sum_univ_castSucc (Fin.snoc _ _)]
    simpa only [Fin.snoc_castSucc,Fin.snoc_last,add_zero] using ih

theorem binaryPadPartitionTo_antitone {K s : ℕ} {rows : Fin K → ℕ} (hrows : Antitone rows) :
    Antitone (binaryPadPartitionTo rows s) := by
  intro i j hij
  have hij' : i.val ≤ j.val := hij
  unfold binaryPadPartitionTo
  split_ifs with hj hi hi
  · exact hrows (show (⟨i.val,hi⟩ : Fin K) ≤ ⟨j.val,hj⟩ from hij)
  · omega
  · exact Nat.zero_le _
  · rfl

theorem binaryPadPartitionTo_tail_coefficient {r K s v : ℕ} (hKs : K ≤ s) (rows : Fin K → ℕ) :
    binaryTailCauchyCoefficient (r := r) (v := v)
      (binaryShiftedPartition (binaryPadPartitionTo rows s)) =
      binaryTailCauchyCoefficient (r := r) (v := v) (binaryShiftedPartition rows) := by
  induction s, hKs using Nat.le_induction with
  | base => rw [binaryPadPartitionTo_self]
  | succ s hs ih =>
    rw [binaryPadPartitionTo_succ hs,binaryShiftedPartition_snoc_zero,
      binaryTailCauchyCoefficient_snoc_zero,ih]

theorem binaryRestrictPartition_pad {K s : ℕ} (hKs : K ≤ s) (rows : Fin K → ℕ) :
    binaryRestrictPartition hKs (binaryPadPartitionTo rows s) = rows := by
  funext i
  simp only [binaryRestrictPartition,binaryPadPartitionTo,Fin.val_castLE,dite_eq_left i.isLt,Fin.eta]

theorem binaryPadPartitionTo_restrict {K s n : ℕ} (hKs : K ≤ s) (hnK : n ≤ K)
    {rows : Fin s → ℕ} (h : rows ∈ binaryPartitionSet s n) :
    binaryPadPartitionTo (binaryRestrictPartition hKs rows) s = rows := by
  obtain ⟨hs,ha⟩ := binaryPartitionSet_mem_iff.mp h
  funext i
  unfold binaryPadPartitionTo
  split_ifs with hi
  · rfl
  · exact (binaryPartition_row_eq_zero_of_size ha hs i (hnK.trans (Nat.le_of_not_gt hi))).symm

theorem binaryRestrictPartition_mem {K s n : ℕ} (hKs : K ≤ s) (hnK : n ≤ K)
    {rows : Fin s → ℕ} (h : rows ∈ binaryPartitionSet s n) :
    binaryRestrictPartition hKs rows ∈ binaryPartitionSet K n := by
  obtain ⟨hs,ha⟩ := binaryPartitionSet_mem_iff.mp h
  apply binaryPartitionSet_mem_iff.mpr
  constructor
  · rw [← binaryPadPartitionTo_sum hKs, binaryPadPartitionTo_restrict hKs hnK h, hs]
  · exact fun i j hij ↦ ha (show Fin.castLE hKs i ≤ Fin.castLE hKs j from hij)

theorem binaryTailCauchyCoefficient_staircase {r s v : ℕ} :
    binaryTailCauchyCoefficient (r := r) (v := v) (weightStaircase s) = 1 := by
  let rows : Fin 0 → ℕ := fun i ↦ Fin.elim0 i
  have he : binaryShiftedPartition (binaryPadPartitionTo rows s) = weightStaircase s := by
    funext i
    simp [binaryShiftedPartition,binaryPadPartitionTo]
  rw [← he,binaryPadPartitionTo_tail_coefficient (Nat.zero_le s)]
  simp [binaryTailCauchyCoefficient]

theorem binaryHookProduct_padTo_rows {R : Type*} [CommMonoid R] {K s : ℕ}
    (hKs : K ≤ s) (rows : Fin K → ℕ) (f : ℕ → ℕ → ℕ → R) :
    (∏ i : Fin s, ∏ c ∈ Finset.range (binaryPadPartitionTo rows s i),
      f i.val c (binaryHookLength (binaryPadPartitionTo rows s) i c)) =
    ∏ i : Fin K, ∏ c ∈ Finset.range (rows i), f i.val c (binaryHookLength rows i c) := by
  induction s, hKs using Nat.le_induction with
  | base => rw [binaryPadPartitionTo_self]
  | succ s h ih =>
    rw [binaryPadPartitionTo_succ h]
    rw [Fin.prod_univ_castSucc (fun i : Fin (s+1) ↦
      ∏ c ∈ Finset.range ((Fin.snoc (binaryPadPartitionTo rows s) 0 : Fin (s+1) → ℕ) i),
        f i.val c (binaryHookLength (Fin.snoc (binaryPadPartitionTo rows s) 0) i c))]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Finset.range_zero, Finset.prod_empty, mul_one,
      Fin.val_castSucc, binaryHookLength_snoc_zero]
    exact ih

end Foulkes.FixedScale
