import Foulkes.FixedScale.BinaryMatchedError
import Foulkes.FixedScale.BinaryTableauRows

open scoped BigOperators

namespace Foulkes.FixedScale

private theorem binaryCommonDisplacement_eq_sums {K : ℕ} {m : Fin K → ℕ}
    {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m) :
    binaryCommonDisplacement hrows =
      (∑ j ∈ Finset.range (∑ v, m v), (j : ℝ)) - ∑ s : BinaryCommonCells rows, binaryCommonCellShift s := by
  unfold binaryCommonDisplacement
  rw [Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (j : ℝ))]
  exact congrArg (fun x : ℝ ↦ x - ∑ s : BinaryCommonCells rows, binaryCommonCellShift s)
    (Equiv.sum_comp (binaryCommonRowMajor hrows) (fun j ↦ (j.val : ℝ)))

private noncomputable def binaryColorShiftSum {K : ℕ} (rows : BinarySmallShapes K) (v : Fin K) : ℝ :=
  ∑ i : Fin K, ∑ c ∈ Finset.range (rows v i), ((v.val : ℝ)+i.val-c)

private noncomputable def binaryFirstColorShiftSum (μ : _root_.YoungDiagram) : ℝ :=
  ∑ c ∈ μ.cells, ((c.1 : ℝ)-c.2)

private theorem binaryCommonCellShift_sum_eq {K : ℕ} (rows : BinarySmallShapes (K+1))
    (hs : Antitone (rows 0)) :
    (∑ s : BinaryCommonCells rows, binaryCommonCellShift s) =
      binaryFirstColorShiftSum (binaryDiagramOfRows (rows 0) hs)+∑ v : Fin K, binaryColorShiftSum rows v.succ := by
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma]
  have he (v : Fin (K+1)) :
      (∑ i : Fin (K+1), ∑ c : Fin (rows v i),
        binaryCommonCellShift (⟨v,i,c⟩ : BinaryCommonCells rows)) = binaryColorShiftSum rows v :=
    Finset.sum_congr rfl (fun i _ ↦ Fin.sum_univ_eq_sum_range (fun c ↦ (v.val : ℝ)+i.val-c) _)
  simp_rw [he]
  rw [Fin.sum_univ_succ]
  unfold binaryFirstColorShiftSum
  let μ := binaryDiagramOfRows (rows 0) hs
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.cells) (t := Finset.range (K+1))
    (g := Prod.fst) (fun c hc ↦ Finset.mem_range.mpr
      ((_root_.YoungDiagram.lt_colLen_zero_of_mem hc).trans_le (colLen_zero_binaryDiagramOfRows_le hs)))
    (fun c : ℕ × ℕ ↦ (c.1 : ℝ)-c.2)]
  congr 1
  have hrow (i : Fin (K+1)) : μ.rowLen i = rows 0 i := rowLen_binaryDiagramOfRows hs i
  unfold binaryColorShiftSum
  simp only [Fin.val_zero,Nat.cast_zero,zero_add,← hrow]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦
    ∑ c ∈ Finset.range (μ.rowLen i), ((i : ℝ)-c)) (K+1)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← _root_.YoungDiagram.row,_root_.YoungDiagram.row_eq_prod,Finset.sum_product,Finset.sum_singleton]

/-- Restoring a degree-one corner adds the previously occupied slot
count minus the new cell's shift to the exact displacement. -/
theorem binaryCommonDisplacement_add_corner {K : ℕ} {m₀ m₁ : Fin (K+1) → ℕ}
    {rows₀ rows₁ : BinarySmallShapes (K+1)}
    (hrows₀ : rows₀ ∈ binarySmallShapeSet m₀) (hrows₁ : rows₁ ∈ binarySmallShapeSet m₁)
    (hSame : ∀ v : Fin K, rows₀ v.succ = rows₁ v.succ) {c : ℕ × ℕ} :
    let h₀ := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₀ (0 : Fin (K+1)))).2
    let h₁ := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₁ (0 : Fin (K+1)))).2
    let ν := binaryDiagramOfRows (rows₀ 0) h₀
    let μ := binaryDiagramOfRows (rows₁ 0) h₁
    μ.IsCorner c → ν = μ.erase c →
      binaryCommonDisplacement hrows₁ = binaryCommonDisplacement hrows₀+
        ((∑ v, m₀ v : ℕ) : ℝ)-((c.1 : ℝ)-c.2) := by
  intro h₀ h₁ ν μ hc hEq
  have hcm (v : Fin K) : m₀ v.succ = m₁ v.succ := by
    have h0 := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₀ v.succ)).1
    have h1 := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₁ v.succ)).1
    rw [← h0,← h1,hSame v]
  have h₀card : ν.card = m₀ 0 := (card_binaryDiagramOfRows h₀).trans
    (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₀ (0 : Fin (K+1)))).1
  have h₁card : μ.card = m₁ 0 := (card_binaryDiagramOfRows h₁).trans
    (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₁ (0 : Fin (K+1)))).1
  have hCard : (∑ v, m₁ v) = (∑ v, m₀ v)+1 := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,show (∑ v : Fin K, m₀ v.succ) = ∑ v : Fin K, m₁ v.succ from
      Finset.sum_congr rfl (fun v _ ↦ hcm v)]
    have hh := hc.card_erase
    rw [← hEq,h₀card,h₁card] at hh
    omega
  have hH : (∑ v : Fin K, binaryColorShiftSum rows₀ v.succ) =
      ∑ v : Fin K, binaryColorShiftSum rows₁ v.succ := by
    apply Finset.sum_congr rfl
    intro v _
    simp only [binaryColorShiftSum,hSame v]
  have hF : binaryFirstColorShiftSum μ = binaryFirstColorShiftSum ν+((c.1 : ℝ)-c.2) := by
    unfold binaryFirstColorShiftSum
    rw [hEq,hc.cells_erase,Finset.sum_erase_add _ _ ((_root_.YoungDiagram.mem_cells c).mpr hc.mem)]
  rw [binaryCommonDisplacement_eq_sums hrows₀,binaryCommonDisplacement_eq_sums hrows₁,
    binaryCommonCellShift_sum_eq rows₀ h₀,binaryCommonCellShift_sum_eq rows₁ h₁,hH,hCard,
    Finset.sum_range_succ,hF]
  ring

/-- The matched displacement cannot decrease when restoring one box
in the first color and keeping the other colors fixed. -/
theorem binaryCommonDisplacement_le_add_corner {K : ℕ} {m₀ m₁ : Fin (K+1) → ℕ}
    {rows₀ rows₁ : BinarySmallShapes (K+1)}
    (hrows₀ : rows₀ ∈ binarySmallShapeSet m₀) (hrows₁ : rows₁ ∈ binarySmallShapeSet m₁)
    (hSame : ∀ v : Fin K, rows₀ v.succ = rows₁ v.succ) {c : ℕ × ℕ} :
    let h₀ := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₀ (0 : Fin (K+1)))).2
    let h₁ := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₁ (0 : Fin (K+1)))).2
    let ν := binaryDiagramOfRows (rows₀ 0) h₀
    let μ := binaryDiagramOfRows (rows₁ 0) h₁
    μ.IsCorner c → ν = μ.erase c → binaryCommonDisplacement hrows₀ ≤ binaryCommonDisplacement hrows₁ := by
  intro h₀ h₁ ν μ hc hEq
  rw [binaryCommonDisplacement_add_corner hrows₀ hrows₁ hSame hc hEq]
  have hcol : μ.colLen 0 ≤ μ.card := by
    rw [_root_.YoungDiagram.colLen_eq_card]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hcard := hc.card_erase
  have hrow : c.1 ≤ ν.card := by
    have hC := hc.fst_lt_colLen_zero
    rw [← hEq] at hcard
    omega
  have h₀card : ν.card = m₀ 0 := (card_binaryDiagramOfRows h₀).trans
    (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₀ (0 : Fin (K+1)))).1
  have hL : c.1 ≤ ∑ v, m₀ v := by
    rw [h₀card] at hrow
    exact hrow.trans (Finset.single_le_sum (f := m₀) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0))
  have hL' : (c.1 : ℝ) ≤ ((∑ v, m₀ v : ℕ) : ℝ) := by exact_mod_cast hL
  linarith only [hL',show (0 : ℝ) ≤ c.2 by positivity]

private noncomputable def binaryDiagramDisplacement (s : ℕ) (μ : _root_.YoungDiagram) : ℝ :=
  (∑ j ∈ Finset.range (s+μ.card), (j : ℝ))-binaryFirstColorShiftSum μ

private theorem binaryDiagramDisplacement_erase_le (s : ℕ) {μ : _root_.YoungDiagram} {c : ℕ × ℕ}
    (hc : μ.IsCorner c) : binaryDiagramDisplacement s (μ.erase c) ≤ binaryDiagramDisplacement s μ := by
  have h_card := hc.card_erase
  have h_S : s+μ.card = s+(μ.erase c).card+1 := by omega
  unfold binaryDiagramDisplacement binaryFirstColorShiftSum
  rw [h_S,Finset.sum_range_succ]
  have hF : (∑ d ∈ μ.cells, ((d.1 : ℝ)-d.2)) =
      (∑ d ∈ (μ.erase c).cells, ((d.1 : ℝ)-d.2))+((c.1 : ℝ)-c.2) := by
    rw [hc.cells_erase,Finset.sum_erase_add _ _ ((_root_.YoungDiagram.mem_cells c).mpr hc.mem)]
  rw [hF]
  have hcol : μ.colLen 0 ≤ μ.card := by
    rw [_root_.YoungDiagram.colLen_eq_card]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hi : c.1 ≤ s+(μ.erase c).card := by
    have hlt := hc.fst_lt_colLen_zero
    omega
  have hi' : (c.1 : ℝ) ≤ ((s+(μ.erase c).card : ℕ) : ℝ) := by exact_mod_cast hi
  linarith only [hi',show (0 : ℝ) ≤ c.2 by positivity]

private theorem binaryDiagramDisplacement_mono (s : ℕ) {μ ν : _root_.YoungDiagram} (hle : ν ≤ μ) :
    binaryDiagramDisplacement s ν ≤ binaryDiagramDisplacement s μ := by
  have hcard : ν.card ≤ μ.card := Finset.card_le_card hle
  obtain ⟨p,hp⟩ := Nat.exists_eq_add_of_le hcard
  clear hcard
  induction p generalizing μ with
  | zero =>
    have hcard : μ.cells.card ≤ ν.cells.card := by
      change μ.card ≤ ν.card
      omega
    have he : μ = ν := _root_.YoungDiagram.ext (Finset.eq_of_subset_of_card_le hle hcard).symm
    rw [he]
  | succ p ih =>
    obtain ⟨c,hc,hnc⟩ := youngDiagram_exists_corner_outside (by omega : ν.card < μ.card)
    have hν : ν ≤ μ.erase c := by
      intro d hd
      exact hc.mem_erase_iff.mpr ⟨hle hd,fun hdc ↦ hnc (hdc ▸ hd)⟩
    have hcard := hc.card_erase
    exact (ih hν (by omega)).trans (binaryDiagramDisplacement_erase_le s hc)

/-- Keeping the higher colors fixed, any inclusion of the first
positive-color shape increases the actual matched displacement. -/
theorem binaryCommonDisplacement_mono_firstColor {K : ℕ} {m₀ m₁ : Fin (K+1) → ℕ}
    {rows₀ rows₁ : BinarySmallShapes (K+1)}
    (hrows₀ : rows₀ ∈ binarySmallShapeSet m₀) (hrows₁ : rows₁ ∈ binarySmallShapeSet m₁)
    (hSame : ∀ v : Fin K, rows₀ v.succ = rows₁ v.succ) (hle : rows₀ 0 ≤ rows₁ 0) :
    binaryCommonDisplacement hrows₀ ≤ binaryCommonDisplacement hrows₁ := by
  let h₀ := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₀ (0 : Fin (K+1)))).2
  let h₁ := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₁ (0 : Fin (K+1)))).2
  let ν := binaryDiagramOfRows (rows₀ 0) h₀
  let μ := binaryDiagramOfRows (rows₁ 0) h₁
  let s := ∑ v : Fin K, m₁ v.succ
  have hν : ν.card = m₀ 0 := (card_binaryDiagramOfRows h₀).trans
    (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₀ (0 : Fin (K+1)))).1
  have hμ : μ.card = m₁ 0 := (card_binaryDiagramOfRows h₁).trans
    (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₁ (0 : Fin (K+1)))).1
  have hcount (v : Fin K) : m₀ v.succ = m₁ v.succ := by
    have h0 := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₀ v.succ)).1
    have h1 := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₁ v.succ)).1
    rw [← h0,← h1,hSame v]
  have hνc : (∑ v, m₀ v) = s+ν.card := by
    rw [hν,Fin.sum_univ_succ,add_comm,show (∑ v : Fin K, m₀ v.succ) = s from
      Finset.sum_congr rfl (fun v _ ↦ hcount v)]
  have hμc : (∑ v, m₁ v) = s+μ.card := by rw [hμ,Fin.sum_univ_succ,add_comm]
  have hH : (∑ v : Fin K, binaryColorShiftSum rows₀ v.succ) = ∑ v : Fin K, binaryColorShiftSum rows₁ v.succ :=
    Finset.sum_congr rfl (fun v _ ↦ by simp only [binaryColorShiftSum,hSame v])
  have hD := binaryDiagramDisplacement_mono s ((binaryDiagramOfRows_le_iff h₀ h₁).mpr hle)
  unfold binaryDiagramDisplacement at hD
  rw [binaryCommonDisplacement_eq_sums hrows₀,binaryCommonDisplacement_eq_sums hrows₁,
    binaryCommonCellShift_sum_eq rows₀ h₀,binaryCommonCellShift_sum_eq rows₁ h₁,hνc,hμc,hH]
  linarith only [hD]

/-- The real matched displacement is an integer, so a strictly
positive displacement is at least one. -/
theorem binaryCommonDisplacement_one_le_of_pos {K : ℕ} {m : Fin K → ℕ} {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) (hpos : 0 < binaryCommonDisplacement hrows) :
    1 ≤ binaryCommonDisplacement hrows := by
  let J : ℤ := ∑ s : BinaryCommonCells rows,
    (((binaryCommonRowMajor hrows s).val : ℤ)-((s.1.val : ℤ)+s.2.1.val-s.2.2.val))
  have hJ : binaryCommonDisplacement hrows = (J : ℝ) := by
    unfold binaryCommonDisplacement J binaryCommonCellShift
    push_cast
    rfl
  rw [hJ] at hpos ⊢
  have hj : 0 < J := by exact_mod_cast hpos
  exact_mod_cast (show 1 ≤ J by omega)

end Foulkes.FixedScale
