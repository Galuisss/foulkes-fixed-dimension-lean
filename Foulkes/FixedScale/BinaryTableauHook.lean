import Foulkes.FixedScale.BinaryHookContent
import Foulkes.FixedScale.BinaryTableauRows
import Foulkes.TauCeti.Combinatorics.Young.HookLength.Formula

open scoped BigOperators

namespace Foulkes.FixedScale

/-- The hook in the finite row model agrees with the hook of the same
cell in the Young diagram. -/
theorem binaryHookLength_eq_diagram {K : ℕ} {rows : Fin K → ℕ} (hrows : Antitone rows)
    (i : Fin K) {c : ℕ} (hc : c < rows i) :
    binaryHookLength rows i c = _root_.YoungDiagram.hookLength (binaryDiagramOfRows rows hrows) (i,c) := by
  let μ := binaryDiagramOfRows rows hrows
  have hleg : binaryHookLeg rows i c = μ.colLen c-i.val-1 := by
    let S := (Finset.Ioi i).filter (fun j ↦ c < rows j)
    have hS : S.map Fin.valEmbedding = Finset.Ico (i.val+1) (μ.colLen c) := by
      ext j
      constructor
      · intro hj
        obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
        have hk₁ := Finset.mem_Ioi.mp (Finset.mem_filter.mp hk).1
        have hk₂ := (Finset.mem_filter.mp hk).2
        have hm : (k.val,c) ∈ μ := (mem_binaryDiagramOfRows hrows).mpr ⟨k.isLt,hk₂⟩
        exact Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt hk₁,_root_.YoungDiagram.mem_iff_lt_colLen.mp hm⟩
      · intro hj
        obtain ⟨hi,hμ⟩ := Finset.mem_Ico.mp hj
        have hm : (j,c) ∈ μ := _root_.YoungDiagram.mem_iff_lt_colLen.mpr hμ
        obtain ⟨hjK,hjC⟩ := (mem_binaryDiagramOfRows hrows).mp hm
        exact Finset.mem_map.mpr ⟨⟨j,hjK⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Ioi.mpr (Nat.lt_of_succ_le hi),hjC⟩,rfl⟩
    change S.card = _
    rw [← Finset.card_map Fin.valEmbedding,hS,Nat.card_Ico]
    omega
  have hrow : μ.rowLen i = rows i := rowLen_binaryDiagramOfRows hrows i
  rw [binaryHookLength,hleg,_root_.YoungDiagram.hookLength_def,_root_.YoungDiagram.armLength_def,
    _root_.YoungDiagram.legLength_def]
  change rows i-c+(μ.colLen c-i.val-1) = μ.rowLen i-c-1+(μ.colLen c-i.val-1)+1
  omega

def binaryIntegerHookProduct {K : ℕ} (rows : Fin K → ℕ) : ℕ :=
  ∏ i : Fin K, ∏ c ∈ Finset.range (rows i), binaryHookLength rows i c

/-- The hook-length formula for the same finite hook product used in
binary principal specialization. -/
theorem binaryStandardCount_mul_hookProduct {K : ℕ} (rows : Fin K → ℕ) (hrows : Antitone rows) :
    binaryStandardCount ⟨rows,hrows⟩ * binaryIntegerHookProduct rows = (∑ i, rows i).factorial := by
  let μ := binaryDiagramOfRows rows hrows
  have hμ : μ.colLen 0 ≤ K := colLen_zero_binaryDiagramOfRows_le hrows
  have h := TauCeti.standardCount_mul_prod_hookLength μ
  rw [_root_.YoungDiagram.prod_cells_eq_prod_range μ hμ (_root_.YoungDiagram.hookLength μ),
    ← Fin.prod_univ_eq_prod_range (fun i ↦
      ∏ j ∈ Finset.range (μ.rowLen i), _root_.YoungDiagram.hookLength μ (i,j)) K] at h
  have hP : (∏ i : Fin K, ∏ j ∈ Finset.range (μ.rowLen i), _root_.YoungDiagram.hookLength μ (i,j)) =
      binaryIntegerHookProduct rows := by
    unfold binaryIntegerHookProduct
    apply Finset.prod_congr rfl
    intro i _
    rw [show μ.rowLen i = rows i from rowLen_binaryDiagramOfRows hrows i]
    exact Finset.prod_congr rfl (fun c hc ↦ (binaryHookLength_eq_diagram hrows i (Finset.mem_range.mp hc)).symm)
  rw [hP,show μ.card = ∑ i, rows i from card_binaryDiagramOfRows hrows] at h
  exact h

theorem binaryStandardCount_pos {K : ℕ} (rows : Fin K → ℕ) (hrows : Antitone rows) :
    0 < binaryStandardCount ⟨rows,hrows⟩ := by
  have h := binaryStandardCount_mul_hookProduct rows hrows
  by_contra! he
  rw [Nat.eq_zero_of_le_zero he,zero_mul] at h
  exact (Nat.factorial_pos _).ne' h.symm

theorem binaryIntegerHookProduct_pos {K : ℕ} (rows : Fin K → ℕ) : 0 < binaryIntegerHookProduct rows := by
  unfold binaryIntegerHookProduct
  exact Finset.prod_pos fun i _ ↦ Finset.prod_pos fun _ hc ↦ binaryHookLength_pos (Finset.mem_range.mp hc)

/-- Adding one cell changes the integer hook product by the exact
one-step tableau weight factor used in the binary comparison. -/
theorem binaryIntegerHookProduct_ratio_one_box {K : ℕ} {rows next : Fin K → ℕ}
    (hrows : Antitone rows) (hnext : Antitone next)
    (hsize : (∑ i, next i) = (∑ i, rows i)+1) :
    (binaryIntegerHookProduct rows : ℝ)/(binaryIntegerHookProduct next : ℝ) =
      (binaryStandardCount ⟨next,hnext⟩ : ℝ)/
        (((∑ i, rows i : ℕ) + 1 : ℕ) * (binaryStandardCount ⟨rows,hrows⟩ : ℝ)) := by
  have hr := binaryStandardCount_mul_hookProduct rows hrows
  have hn := binaryStandardCount_mul_hookProduct next hnext
  rw [hsize,Nat.factorial_succ,← hr] at hn
  have hp : (binaryIntegerHookProduct next : ℝ) ≠ 0 := by exact_mod_cast (binaryIntegerHookProduct_pos next).ne'
  have hs : (binaryStandardCount ⟨rows,hrows⟩ : ℝ) ≠ 0 := by exact_mod_cast (binaryStandardCount_pos rows hrows).ne'
  apply (div_eq_div_iff hp (mul_ne_zero (by positivity) hs)).2
  have he : (binaryStandardCount ⟨next,hnext⟩ : ℝ)*binaryIntegerHookProduct next =
      (((∑ i, rows i : ℕ) + 1 : ℕ) : ℝ) *
        ((binaryStandardCount ⟨rows,hrows⟩ : ℝ)*binaryIntegerHookProduct rows) := by exact_mod_cast hn
  rw [he]
  ring

end Foulkes.FixedScale
