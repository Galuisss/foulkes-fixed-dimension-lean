import Foulkes.FixedScale.BinaryTableauPaths
import Mathlib.Data.List.Sort

open scoped BigOperators

namespace Foulkes.FixedScale

/-- The Young diagram recorded by the binary calculation's finite row sequence. -/
def binaryDiagramOfRows {K : ℕ} (rows : Fin K → ℕ) (hrows : Antitone rows) : _root_.YoungDiagram :=
  _root_.YoungDiagram.ofRowLens (List.ofFn rows) hrows.sortedGE_ofFn

@[simp] theorem mem_binaryDiagramOfRows {K i j : ℕ} {rows : Fin K → ℕ} (hrows : Antitone rows) :
    (i,j) ∈ binaryDiagramOfRows rows hrows ↔ ∃ h : i < K, j < rows ⟨i,h⟩ := by
  simp only [binaryDiagramOfRows,_root_.YoungDiagram.mem_ofRowLens,List.length_ofFn,List.getElem_ofFn]

@[simp] theorem rowLen_binaryDiagramOfRows {K : ℕ} {rows : Fin K → ℕ}
    (hrows : Antitone rows) (i : Fin K) : (binaryDiagramOfRows rows hrows).rowLen i = rows i := by
  let j : Fin (List.ofFn rows).length := ⟨i.val,by simp⟩
  have h := _root_.YoungDiagram.rowLen_ofRowLens (hw := hrows.sortedGE_ofFn) j
  change (binaryDiagramOfRows rows hrows).rowLen i = (List.ofFn rows)[i.val] at h
  simpa only [List.getElem_ofFn,Fin.eta] using h

theorem colLen_zero_binaryDiagramOfRows_le {K : ℕ} {rows : Fin K → ℕ} (hrows : Antitone rows) :
    (binaryDiagramOfRows rows hrows).colLen 0 ≤ K := by
  by_contra! h
  have hc : (K,0) ∈ binaryDiagramOfRows rows hrows := _root_.YoungDiagram.mem_iff_lt_colLen.mpr h
  obtain ⟨hh,_⟩ := (mem_binaryDiagramOfRows hrows).mp hc
  omega

@[simp] theorem card_binaryDiagramOfRows {K : ℕ} {rows : Fin K → ℕ} (hrows : Antitone rows) :
    (binaryDiagramOfRows rows hrows).card = ∑ i, rows i := by
  let μ := binaryDiagramOfRows rows hrows
  have hcol := colLen_zero_binaryDiagramOfRows_le hrows
  change μ.card = _
  rw [_root_.YoungDiagram.card_eq_sum_range_rowLen μ hcol,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ μ.rowLen i)]
  simp only [μ,rowLen_binaryDiagramOfRows]

theorem binaryDiagramOfRows_le_iff {K : ℕ} {r s : Fin K → ℕ}
    (hr : Antitone r) (hs : Antitone s) :
    binaryDiagramOfRows r hr ≤ binaryDiagramOfRows s hs ↔ r ≤ s := by
  constructor
  · intro h i
    by_contra! hlt
    have hc : (i.val,s i) ∈ binaryDiagramOfRows r hr := (mem_binaryDiagramOfRows hr).mpr ⟨i.isLt,hlt⟩
    obtain ⟨_,he⟩ := (mem_binaryDiagramOfRows hs).mp (h hc)
    exact (lt_irrefl (s i)) he
  · intro h c hc
    obtain ⟨hi,hj⟩ := (mem_binaryDiagramOfRows hr).mp hc
    exact (mem_binaryDiagramOfRows hs).mpr ⟨hi,hj.trans_le (h _)⟩

private def binaryDiagramRowsEmbedding (K : ℕ) :
    { rows : Fin K → ℕ // Antitone rows } ↪ _root_.YoungDiagram where
  toFun rows := binaryDiagramOfRows rows.val rows.property
  inj' := by
    intro r s h
    apply Subtype.ext
    funext i
    simpa only [rowLen_binaryDiagramOfRows] using congrArg (fun μ : _root_.YoungDiagram ↦ μ.rowLen i) h

/-- The standard-tableau weight for a binary shape represented as a finite row sequence. -/
noncomputable def binaryStandardCount {K : ℕ} (r : { rows : Fin K → ℕ // Antitone rows }) : ℕ :=
  TauCeti.standardCount (binaryDiagramOfRows r.val r.property)

theorem binary_standardCount_sum_rows_le {K p : ℕ} {μ : { rows : Fin K → ℕ // Antitone rows }}
    (S : Finset { rows : Fin K → ℕ // Antitone rows })
    (hS : ∀ ν ∈ S, ν.val ≤ μ.val ∧ (∑ i, ν.val i)+p = ∑ i, μ.val i) :
    (∑ ν ∈ S, binaryStandardCount ν) ≤ binaryStandardCount μ := by
  let e := binaryDiagramRowsEmbedding K
  calc
    _ = ∑ ν ∈ S.map e, TauCeti.standardCount ν := (Finset.sum_map S e _).symm
    _ ≤ _ := by
      apply binary_standardCount_sum_subdiagrams_le (p := p)
      intro τ hτ
      obtain ⟨ν,hν,rfl⟩ := Finset.mem_map.mp hτ
      have h := hS ν hν
      change binaryDiagramOfRows ν.val ν.property ≤ binaryDiagramOfRows μ.val μ.property ∧
        (binaryDiagramOfRows ν.val ν.property).card+p = (binaryDiagramOfRows μ.val μ.property).card
      exact ⟨(binaryDiagramOfRows_le_iff ν.property μ.property).mpr h.1,
        by simpa only [card_binaryDiagramOfRows] using h.2⟩

/-- For given vertical-strip sizes, the sum of the initial tableau
weights of every two-step Pieri path is at most that of the final shape. -/
theorem binary_standardCount_sum_rows_two_steps_le {K i j : ℕ}
    {μ : { rows : Fin K → ℕ // Antitone rows }}
    (S : Finset { rows : Fin K → ℕ // Antitone rows })
    (T : { rows : Fin K → ℕ // Antitone rows } → Finset { rows : Fin K → ℕ // Antitone rows })
    (hS : ∀ τ ∈ S, τ.val ≤ μ.val ∧ (∑ k, τ.val k)+j = ∑ k, μ.val k)
    (hT : ∀ τ ∈ S, ∀ ν ∈ T τ, ν.val ≤ τ.val ∧ (∑ k, ν.val k)+i = ∑ k, τ.val k) :
    (∑ τ ∈ S, ∑ ν ∈ T τ, binaryStandardCount ν) ≤ binaryStandardCount μ := by
  calc
    _ ≤ ∑ τ ∈ S, binaryStandardCount τ := Finset.sum_le_sum (fun τ hτ ↦
      binary_standardCount_sum_rows_le (T τ) (hT τ hτ))
    _ ≤ _ := binary_standardCount_sum_rows_le S hS

end Foulkes.FixedScale
