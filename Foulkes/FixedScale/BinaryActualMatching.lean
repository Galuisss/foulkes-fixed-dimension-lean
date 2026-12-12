import Foulkes.FixedScale.BinaryPairedInversion

open Filter Topology
open scoped BigOperators

namespace Foulkes.FixedScale

private def binaryPrefix {K : ℕ} (f : Fin K → ℕ) (i : Fin K) : ℕ :=
  ∑ k ∈ Finset.Iio i, f k

private theorem prefix_add_eq_Iic {K : ℕ} (f : Fin K → ℕ) (i : Fin K) :
    binaryPrefix f i + f i = ∑ j ∈ Finset.Iic i, f j := by
  rw [Finset.Iic_eq_cons_Iio,Finset.sum_cons]
  exact Nat.add_comm _ _

private theorem prefix_add_le_sum {K : ℕ} (f : Fin K → ℕ) (i : Fin K) :
    binaryPrefix f i + f i ≤ ∑ j, f j := by
  rw [prefix_add_eq_Iic]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)

private theorem prefix_add_le_prefix {K : ℕ} (f : Fin K → ℕ) {i j : Fin K} (hij : i < j) :
    binaryPrefix f i + f i ≤ binaryPrefix f j := by
  rw [prefix_add_eq_Iic]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk ↦ Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hk).trans_lt hij)) (fun _ _ _ ↦ Nat.zero_le _)

private def sigmaRowMajorMap {K : ℕ} (f : Fin K → ℕ) :
    (Σ i : Fin K, Fin (f i)) → Fin (∑ i, f i) := fun s ↦
  ⟨binaryPrefix f s.1+s.2.val, (Nat.add_lt_add_left s.2.isLt _).trans_le (prefix_add_le_sum f s.1)⟩

private theorem sigmaRowMajorMap_injective {K : ℕ} (f : Fin K → ℕ) :
    Function.Injective (sigmaRowMajorMap f) := by
  intro a b hab
  obtain ⟨i,c⟩ := a
  obtain ⟨j,e⟩ := b
  have h := congrArg (fun s : Fin (∑ t, f t) ↦ s.val) hab
  change binaryPrefix f i+c.val = binaryPrefix f j+e.val at h
  rcases lt_trichotomy i j with hlt | he | hgt
  · have hp := prefix_add_le_prefix f hlt
    have hc := c.isLt
    omega
  · subst j
    have heq : c = e := Fin.ext (by omega)
    rw [heq]
  · have hp := prefix_add_le_prefix f hgt
    have he := e.isLt
    omega

private noncomputable def sigmaRowMajorEquiv {K : ℕ} (f : Fin K → ℕ) :
    (Σ i : Fin K, Fin (f i)) ≃ Fin (∑ i, f i) :=
  Equiv.ofBijective (sigmaRowMajorMap f) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨sigmaRowMajorMap_injective f, by rw [Fintype.card_sigma,Fintype.card_fin]; simp⟩)

private theorem sigmaRowMajorEquiv_val {K : ℕ} (f : Fin K → ℕ) (i : Fin K) (c : Fin (f i)) :
    (sigmaRowMajorEquiv f ⟨i,c⟩).val = binaryPrefix f i+c.val := rfl

noncomputable def binaryCommonRowMajor {K : ℕ} {m : Fin K → ℕ} {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) :
    BinaryCommonCells rows ≃ Fin (∑ v, m v) :=
  (Equiv.sigmaCongrRight (fun v ↦ sigmaRowMajorEquiv (rows v))).trans
    ((sigmaRowMajorEquiv (fun v ↦ ∑ i, rows v i)).trans
      (finCongr (Finset.sum_congr rfl fun v _ ↦
        (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows v)).1)))

private theorem binaryCommonRowMajor_val {K : ℕ} {m : Fin K → ℕ} {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) (s : BinaryCommonCells rows) :
    (binaryCommonRowMajor hrows s).val =
      binaryPrefix m s.1 + binaryPrefix (rows s.1) s.2.1 + s.2.2.val := by
  have h (v : Fin K) : (∑ i, rows v i) = m v :=
    (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows v)).1
  change binaryPrefix (fun v ↦ ∑ i, rows v i) s.1 +
    (binaryPrefix (rows s.1) s.2.1+s.2.2.val) = _
  unfold binaryPrefix
  simp_rw [h]
  omega

private theorem prefix_ge_row {K : ℕ} {f : Fin K → ℕ} (hf : Antitone f) {i : Fin K}
    (hi : 0 < f i) : i.val ≤ binaryPrefix f i := by
  unfold binaryPrefix
  rw [← Fin.card_Iio]
  calc
    _ = ∑ _j ∈ Finset.Iio i, (1 : ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun j hj ↦ hi.trans_le (hf (Finset.mem_Iio.mp hj).le)

theorem binaryCommonRowMajor_first_strict {K : ℕ} {m : Fin K → ℕ} {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) (s : BinaryCommonCells rows)
    (hv : s.1.val = 0) (hc : 0 < s.2.2.val) :
    binaryCommonCellShift s < ((binaryCommonRowMajor hrows s).val : ℝ) := by
  have hpart := binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows s.1)
  have hi := prefix_ge_row hpart.2 ((Nat.zero_le _).trans_lt s.2.2.isLt)
  have hi' : (s.2.1.val : ℝ) ≤ binaryPrefix (rows s.1) s.2.1 := by exact_mod_cast hi
  have hc' : (0 : ℝ) < s.2.2.val := by exact_mod_cast hc
  rw [binaryCommonRowMajor_val,binaryCommonCellShift,hv]
  push_cast
  linarith only [hi',hc',show (0 : ℝ) ≤ binaryPrefix m s.1 by positivity]

theorem binaryCommonRowMajor_shift_le {K i j : ℕ} (hK : 0 < K)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j)
    {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    (hlong : 9*K ≤ 10*(∑ v, m v)) (s : BinaryCommonCells rows) :
    binaryCommonCellShift s ≤ ((binaryCommonRowMajor hrows s).val : ℝ) ∧
      (0 < s.1.val → binaryCommonCellShift s < ((binaryCommonRowMajor hrows s).val : ℝ)) := by
  have : NeZero K := ⟨hK.ne'⟩
  have hpart := binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows s.1)
  have hrow := prefix_ge_row hpart.2 ((Nat.zero_le _).trans_lt s.2.2.isLt)
  by_cases hv : 0 < s.1.val
  · have hv₀ : (0 : Fin K) < s.1 := hv
    have ht₀ : s.1 ∈ (Finset.univ : Finset (Fin K)).erase 0 :=
      Finset.mem_erase.mpr ⟨hv₀.ne',Finset.mem_univ _⟩
    have hcounts := (Finset.mem_filter.mp hm).2
    unfold binaryWeightedCounts at hcounts
    let S := (Finset.univ : Finset (Fin K)).erase 0
    have hl : (∑ v, m v) = m 0 + ∑ v ∈ S, m v := by
      simpa only [S,add_comm] using (Finset.sum_erase_add Finset.univ m (Finset.mem_univ (0 : Fin K))).symm
    have hw := Finset.sum_erase_add (Finset.univ : Finset (Fin K))
      (fun v ↦ (v.val+1)*m v) (Finset.mem_univ (0 : Fin K))
    simp only [Fin.val_zero, Nat.zero_add, one_mul] at hw
    have htotal : K = i+j+m 0+(∑ v ∈ S, (v.val+1)*m v) := by
      dsimp only [S]
      omega
    have hsep := binary_long_group_separation S (v := fun v ↦ v.val+1)
      (n := m) (fun v hv ↦ by
        have hn := (Finset.mem_erase.mp hv).1
        have he : 0 < v.val := Nat.pos_of_ne_zero (fun he ↦ hn (Fin.ext he))
        omega) hl htotal hlong
    have hn : 0 < m s.1 := by
      have hh : rows s.1 s.2.1 ≤ ∑ z, rows s.1 z :=
        Finset.single_le_sum (f := rows s.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s.2.1)
      rw [hpart.1] at hh
      exact ((Nat.zero_le _).trans_lt s.2.2.isLt).trans_le hh
    have hnv : s.2.1.val < m s.1 := by
      by_contra! hnv
      have hz := binaryPartition_row_eq_zero_of_size hpart.2 hpart.1 s.2.1 hnv
      have hh := s.2.2.isLt
      omega
    have hslot : m 0 ≤ (binaryCommonRowMajor hrows s).val := by
      rw [binaryCommonRowMajor_val]
      have hp : m 0 ≤ binaryPrefix m s.1 := Finset.single_le_sum (f := m)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Iio.mpr hv₀)
      omega
    have hc : binaryCommonCellShift s ≤ ((s.1.val+1+m s.1-2 : ℕ) : ℝ) := by
      unfold binaryCommonCellShift
      have ha : 2 ≤ s.1.val+1+m s.1 := by omega
      rw [Nat.cast_sub ha]
      push_cast
      have he : (s.2.1.val : ℝ)+1 ≤ m s.1 := by exact_mod_cast hnv
      linarith only [he,show (0 : ℝ) ≤ s.2.2.val by positivity]
    have hlt : binaryCommonCellShift s < ((binaryCommonRowMajor hrows s).val : ℝ) := by
      have h₁ := hsep.1
      have h₂ := hsep.2 s.1 ht₀ hn
      have hNat : s.1.val+1+m s.1-2 < (binaryCommonRowMajor hrows s).val := by omega
      exact hc.trans_lt (by exact_mod_cast hNat)
    exact ⟨hlt.le,fun _ ↦ hlt⟩
  · have h0 : s.1.val = 0 := Nat.eq_zero_of_not_pos hv
    have hrow' : (s.2.1.val : ℝ) ≤ binaryPrefix (rows s.1) s.2.1 := by exact_mod_cast hrow
    refine ⟨?_,fun h ↦ (hv h).elim⟩
    rw [binaryCommonRowMajor_val,binaryCommonCellShift,h0]
    push_cast
    linarith only [hrow',show (0 : ℝ) ≤ s.2.2.val by positivity,
      show (0 : ℝ) ≤ binaryPrefix m s.1 by positivity]

end Foulkes.FixedScale
