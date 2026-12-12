import Foulkes.FixedScale.BinaryCommonCounts
import Foulkes.FixedScale.BinaryCommonPartitions

open Foulkes.Finite
open scoped BigOperators

namespace Foulkes.FixedScale

abbrev BinarySmallShapes (K : ℕ) := Fin K → Fin K → ℕ

def binarySmallShapeSet {K : ℕ} (m : Fin K → ℕ) : Finset (BinarySmallShapes K) :=
  Fintype.piFinset (fun v : Fin K ↦ binaryPartitionSet K (m v))

def binaryExtendShapes {K : ℕ} (d : ℕ) (rows : BinarySmallShapes K) :
    binaryPositiveColorExponents d :=
  fun v ↦ binaryShiftedPartition
    (if hv : v.val < K then binaryPadPartitionTo (rows ⟨v.val,hv⟩) (d-v.succ.val+1)
      else (fun _ ↦ 0))

private theorem binary_common_rank_le {K d : ℕ} (hd : 2*K ≤ d) {v : Fin d} (hv : v.val < K) :
    K ≤ d-v.succ.val+1 := by
  have h := v.isLt
  change K ≤ d-(v.val+1)+1
  omega

def binaryRestrictShapes {K d : ℕ} (hd : 2*K ≤ d) (l : binaryPositiveColorExponents d) :
    BinarySmallShapes K := fun v ↦
  let w := Fin.castLE (show K ≤ d by omega) v
  binaryRestrictPartition (binary_common_rank_le hd (show w.val < K from v.isLt))
    (binaryUnshiftPartition (l w))

theorem binaryExtendShapes_mem {K d n : ℕ} (hd : 2*K ≤ d) {m : Fin K → ℕ}
    {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m) :
    binaryExtendShapes d rows ∈ binaryCauchyShapes (binaryExtendCounts d n m) := by
  apply Fintype.mem_piFinset.mpr
  intro v
  apply binaryShiftedPartition_mem_strict
  rw [binaryPartitionSet_mem_iff]
  simp only [binaryExtendCounts, Fin.cons_succ, binaryExtendPositiveCounts]
  split_ifs with hv
  · have hshape := binaryPartitionSet_mem_iff.mp
      (Fintype.mem_piFinset.mp hrows ⟨v.val,hv⟩)
    exact ⟨(binaryPadPartitionTo_sum (binary_common_rank_le hd hv) _).trans hshape.1,
      binaryPadPartitionTo_antitone hshape.2⟩
  · exact ⟨by simp, antitone_const⟩

theorem binaryRestrictShapes_mem {K d n i j : ℕ} (hd : 2*K ≤ d)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j)
    {l : binaryPositiveColorExponents d} (hl : l ∈ binaryCauchyShapes (binaryExtendCounts d n m)) :
    binaryRestrictShapes hd l ∈ binarySmallShapeSet m := by
  apply Fintype.mem_piFinset.mpr
  intro v
  let w := Fin.castLE (show K ≤ d by omega) v
  have hh := Fintype.mem_piFinset.mp hl w
  have he : binaryExtendCounts d n m w.succ = m v := by
    simp only [w,binaryExtendCounts,Fin.cons_succ,binaryExtendPositiveCounts,Fin.val_castLE,
      dite_eq_left v.isLt,Fin.eta]
  rw [he] at hh
  exact binaryRestrictPartition_mem (binary_common_rank_le hd (show w.val < K from v.isLt))
    (Nat.le_of_lt_succ (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hm).1 v)))
    (binaryUnshiftPartition_mem hh)

theorem binaryRestrictShapes_extend {K d : ℕ} (hd : 2*K ≤ d)
    (rows : BinarySmallShapes K) :
    binaryRestrictShapes hd (binaryExtendShapes d rows) = rows := by
  funext v
  unfold binaryRestrictShapes binaryExtendShapes
  dsimp only
  rw [binaryUnshiftPartition_shift]
  simp only [Fin.val_castLE, dite_eq_left v.isLt,Fin.eta,binaryRestrictPartition_pad]

theorem binaryExtendShapes_restrict {K d n i j : ℕ} (hd : 2*K ≤ d)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j)
    {l : binaryPositiveColorExponents d} (hl : l ∈ binaryCauchyShapes (binaryExtendCounts d n m)) :
    binaryExtendShapes d (binaryRestrictShapes hd l) = l := by
  funext v
  have hv0 := Fintype.mem_piFinset.mp hl v
  have hlv := (Finset.mem_filter.mp hv0).2
  rw [← binaryShiftedPartition_unshift hlv]
  apply congrArg binaryShiftedPartition
  change (if hv : v.val < K then
    binaryPadPartitionTo (binaryRestrictShapes hd l ⟨v.val,hv⟩) (d-v.succ.val+1) else _) =
      binaryUnshiftPartition (l v)
  split_ifs with hv
  · have hcount : binaryExtendCounts d n m v.succ = m ⟨v.val,hv⟩ := by
      simp only [binaryExtendCounts,Fin.cons_succ,binaryExtendPositiveCounts,dite_eq_left hv]
    have hmK : m ⟨v.val,hv⟩ ≤ K := Nat.le_of_lt_succ
      (Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hm).1 ⟨v.val,hv⟩))
    dsimp only [binaryRestrictShapes]
    rw [hcount] at hv0
    have hpart := binaryUnshiftPartition_mem hv0
    have hp := binaryPadPartitionTo_restrict (binary_common_rank_le hd hv) hmK hpart
    exact hp
  · have hcount : binaryExtendCounts d n m v.succ = 0 := by
      simp [binaryExtendCounts,binaryExtendPositiveCounts,hv]
    rw [hcount] at hv0
    have hsum := binaryUnshiftPartition_sum hv0
    funext a
    symm
    exact binaryPartition_row_eq_zero_of_size (binaryUnshiftPartition_antitone hlv) hsum a (Nat.zero_le _)

theorem binaryShapes_sum_reindex {R : Type*} [AddCommMonoid R]
    {K d n i j : ℕ} (hd : 2*K ≤ d) {m : Fin K → ℕ}
    (hm : m ∈ binarySmallCountSet K i j) (F : binaryPositiveColorExponents d → R) :
    (∑ l ∈ binaryCauchyShapes (binaryExtendCounts d n m), F l) =
      ∑ rows ∈ binarySmallShapeSet m, F (binaryExtendShapes d rows) := by
  classical
  symm
  apply Finset.sum_bij (fun rows _ ↦ binaryExtendShapes d rows)
  · intro _ h
    exact binaryExtendShapes_mem hd h
  · intro a _ b _ hab
    have he := congrArg (binaryRestrictShapes hd) hab
    simpa only [binaryRestrictShapes_extend] using he
  · intro l hl
    exact ⟨binaryRestrictShapes hd l,binaryRestrictShapes_mem hd hm hl,binaryExtendShapes_restrict hd hm hl⟩
  · intro _ _
    rfl

end Foulkes.FixedScale
