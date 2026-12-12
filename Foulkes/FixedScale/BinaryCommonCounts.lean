import Foulkes.FixedScale.BinaryPadPartitions

open Foulkes.Finite
open scoped BigOperators

namespace Foulkes.FixedScale

def binaryWeightedCounts {K : ℕ} (m : Fin K → ℕ) : ℕ :=
  ∑ v, (v.val+1)*m v

def binarySmallCountSet (K i j : ℕ) : Finset (Fin K → ℕ) :=
  (Fintype.piFinset (fun _ : Fin K ↦ Finset.range (K+1))).filter
    (fun m ↦ binaryWeightedCounts m+i+j=K)

def binaryFullCountSet (d n K i j : ℕ) : Finset (Fin (d+1) → ℕ) :=
  (Finset.piAntidiag Finset.univ n).filter
    (fun m ↦ (∑ v, v.val*m v)+i+j=K)

def binaryExtendPositiveCounts {K : ℕ} (d : ℕ) (m : Fin K → ℕ) (v : Fin d) : ℕ :=
  if h : v.val < K then m ⟨v.val,h⟩ else 0

def binaryExtendCounts {K : ℕ} (d n : ℕ) (m : Fin K → ℕ) : Fin (d+1) → ℕ :=
  Fin.cons (n - ∑ v, m v) (binaryExtendPositiveCounts d m)

def binaryRestrictCounts {d K : ℕ} (hKd : K ≤ d) (m : Fin (d+1) → ℕ) : Fin K → ℕ :=
  fun v ↦ m (Fin.castLE hKd v).succ

private theorem sum_extend_zero_fin {R : Type*} [AddCommMonoid R] {K d : ℕ}
    (hKd : K ≤ d) (f : Fin K → R) :
    (∑ v : Fin d, if h : v.val < K then f ⟨v.val,h⟩ else 0) = ∑ v : Fin K, f v := by
  classical
  let S := Finset.univ.filter (fun v : Fin d ↦ v.val < K)
  have he : (∑ v : Fin d, if h : v.val < K then f ⟨v.val,h⟩ else 0) =
      ∑ v ∈ S, if h : v.val < K then f ⟨v.val,h⟩ else 0 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro v hv hS
    have hnot : ¬ v.val < K := fun h ↦ hS (Finset.mem_filter.mpr ⟨hv,h⟩)
    simp [hnot]
  rw [he]
  refine Finset.sum_bij (fun v hv ↦ ⟨v.val,(Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_ ?_
  · intro v hv
    exact Finset.mem_univ _
  · intro a ha b hb h
    exact Fin.ext (congrArg (fun x : Fin K ↦ x.val) h)
  · intro b _
    refine ⟨Fin.castLE hKd b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, ?_⟩
    rfl
  · intro a ha
    rw [dite_eq_left (Finset.mem_filter.mp ha).2]

theorem binaryExtendPositiveCounts_sum {K d : ℕ} (hKd : K ≤ d) (m : Fin K → ℕ) :
    (∑ v, binaryExtendPositiveCounts d m v) = ∑ v, m v :=
  sum_extend_zero_fin hKd m

theorem binaryExtendPositiveCounts_weighted_sum {K d : ℕ} (hKd : K ≤ d) (m : Fin K → ℕ) :
    (∑ v : Fin d, (v.val+1)*binaryExtendPositiveCounts d m v) = binaryWeightedCounts m := by
  unfold binaryWeightedCounts binaryExtendPositiveCounts
  have h (v : Fin d) : (v.val+1)*(if hv : v.val < K then m ⟨v.val,hv⟩ else 0) =
      if hv : v.val < K then (v.val+1)*m ⟨v.val,hv⟩ else 0 := by split_ifs <;> simp
  simp_rw [h]
  exact sum_extend_zero_fin hKd (fun v ↦ (v.val+1)*m v)

theorem binaryWeightedCounts_ge_total {K : ℕ} (m : Fin K → ℕ) :
    (∑ v, m v) ≤ binaryWeightedCounts m := by
  unfold binaryWeightedCounts
  exact Finset.sum_le_sum fun v _ ↦ by
    calc
      m v = 1*m v := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))

theorem binaryFullCountSet_zero_of_large_color {d n K i j : ℕ} {m : Fin (d+1) → ℕ}
    (hm : m ∈ binaryFullCountSet d n K i j) {v : Fin (d+1)} (hv : K < v.val) : m v = 0 := by
  have hweighted := (Finset.mem_filter.mp hm).2
  have hterm : v.val*m v ≤ ∑ w, w.val*m w :=
    Finset.single_le_sum (f := fun w ↦ w.val*m w) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  by_contra! h
  have hh := Nat.le_mul_of_pos_right v.val (Nat.pos_of_ne_zero h)
  omega

theorem binaryExtendCounts_mem {K d n i j : ℕ} (hKd : K ≤ d) (hKn : K ≤ n)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j) :
    binaryExtendCounts d n m ∈ binaryFullCountSet d n K i j := by
  have hsize := (Finset.mem_filter.mp hm).2
  have htotal : (∑ v, m v) ≤ n := (binaryWeightedCounts_ge_total m).trans (by omega)
  apply Finset.mem_filter.mpr
  constructor
  · apply Finset.mem_piAntidiag.mpr
    constructor
    · unfold binaryExtendCounts
      rw [Fin.sum_univ_succ (Fin.cons _ _), Fin.cons_zero]
      simp only [Fin.cons_succ, binaryExtendPositiveCounts_sum hKd, Nat.sub_add_cancel htotal]
    · intro v _
      exact Finset.mem_univ _
  · rw [Fin.sum_univ_succ (fun v ↦ v.val*binaryExtendCounts d n m v)]
    simpa only [binaryExtendCounts, Fin.val_zero, zero_mul, zero_add, Fin.val_succ, Fin.cons_succ,
      binaryExtendPositiveCounts_weighted_sum hKd] using hsize

theorem binaryRestrictCounts_extend {K d n : ℕ} (hKd : K ≤ d) (m : Fin K → ℕ) :
    binaryRestrictCounts hKd (binaryExtendCounts d n m) = m := by
  funext v
  simp only [binaryRestrictCounts, binaryExtendCounts, Fin.cons_succ, binaryExtendPositiveCounts,
    Fin.val_castLE, dite_eq_left v.isLt, Fin.eta]

theorem binaryExtendCounts_restrict {K d n i j : ℕ} (hKd : K ≤ d)
    {m : Fin (d+1) → ℕ} (hm : m ∈ binaryFullCountSet d n K i j) :
    binaryExtendCounts d n (binaryRestrictCounts hKd m) = m := by
  have hpos : binaryExtendPositiveCounts d (binaryRestrictCounts hKd m) = fun v ↦ m v.succ := by
    funext v
    unfold binaryExtendPositiveCounts
    split_ifs with hv
    · unfold binaryRestrictCounts
      have he : Fin.castLE hKd (⟨v.val,hv⟩ : Fin K) = v := rfl
      rw [he]
    · symm
      exact binaryFullCountSet_zero_of_large_color hm (show K < v.succ.val from Nat.lt_succ_of_le
        (Nat.le_of_not_gt hv))
  funext v
  refine Fin.cases ?_ (fun j ↦ ?_) v
  · have hsum := (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hm).1).1
    rw [Fin.sum_univ_succ m, ← hpos, binaryExtendPositiveCounts_sum hKd] at hsum
    change n-(∑ v, binaryRestrictCounts hKd m v)=m 0
    omega
  · exact congrFun hpos j

theorem binaryRestrictCounts_mem {K d n i j : ℕ} (hKd : K ≤ d) {m : Fin (d+1) → ℕ}
    (hm : m ∈ binaryFullCountSet d n K i j) :
    binaryRestrictCounts hKd m ∈ binarySmallCountSet K i j := by
  let f := binaryRestrictCounts hKd m
  have hw := (Finset.mem_filter.mp hm).2
  rw [← binaryExtendCounts_restrict hKd hm] at hw
  rw [Fin.sum_univ_succ (fun t ↦ t.val*binaryExtendCounts d n f t)] at hw
  simp only [binaryExtendCounts, Fin.val_zero, zero_mul, zero_add, Fin.val_succ, Fin.cons_succ,
    binaryExtendPositiveCounts_weighted_sum hKd] at hw
  apply Finset.mem_filter.mpr
  refine ⟨Fintype.mem_piFinset.mpr ?_,hw⟩
  intro v
  apply Finset.mem_range.mpr
  have hle : f v ≤ ∑ w, f w := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
  have hh := hle.trans (binaryWeightedCounts_ge_total f)
  change f v < K+1
  omega

theorem binaryCounts_sum_reindex {R : Type*} [AddCommMonoid R] {K d n i j : ℕ}
    (hKd : K ≤ d) (hKn : K ≤ n) (F : (Fin (d+1) → ℕ) → R) :
    (∑ m ∈ binaryFullCountSet d n K i j, F m) =
      ∑ m ∈ binarySmallCountSet K i j, F (binaryExtendCounts d n m) := by
  classical
  symm
  apply Finset.sum_bij (fun m _ ↦ binaryExtendCounts d n m)
  · intro m hm
    exact binaryExtendCounts_mem hKd hKn hm
  · intro m hm m' hm' h
    have he := congrArg (binaryRestrictCounts hKd) h
    simpa only [binaryRestrictCounts_extend] using he
  · intro m hm
    exact ⟨binaryRestrictCounts hKd m, binaryRestrictCounts_mem hKd hm, binaryExtendCounts_restrict hKd hm⟩
  · intro _ _
    rfl

end Foulkes.FixedScale
