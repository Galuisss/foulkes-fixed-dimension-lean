import Foulkes.FixedScale.BinaryMatchedError
import Foulkes.FixedScale.BinaryQuantumGrowth
import Foulkes.FixedScale.BinaryQuantumHookProduct

open scoped BigOperators

namespace Foulkes.FixedScale

noncomputable def binaryFirstColorNumerator (β : ℝ) (d : ℕ) (μ : _root_.YoungDiagram) : ℝ :=
  ∏ c ∈ μ.cells, binaryQuantum β ((d : ℝ)+c.2-c.1)

/-- A single degree-one color together with the zero-color Gaussian
factor, keeping the number of all other occupied factors fixed. -/
noncomputable def binaryFirstColorWeight (β : ℝ) (d n s : ℕ) (μ : _root_.YoungDiagram) : ℝ :=
  gaussianFactor β d (n-(s+μ.card))*binaryFirstColorNumerator β d μ /
    binaryDiagramQuantumHookProduct β μ

private theorem gaussianFactor_succ (β : ℝ) (d n : ℕ) :
    gaussianFactor β d (n+1) = gaussianFactor β d n*
      (binaryQuantum β ((d : ℝ)+n+1)/binaryQuantum β ((n : ℝ)+1)) := by
  unfold gaussianFactor
  rw [Finset.prod_range_succ]

private theorem binaryFirstColorNumerator_pos {β : ℝ} {d : ℕ} {μ : _root_.YoungDiagram}
    (hd : μ.colLen 0 ≤ d) : 0 < binaryFirstColorNumerator β d μ := by
  unfold binaryFirstColorNumerator
  apply Finset.prod_pos
  intro c hc
  apply binaryQuantum_pos
  have hr : (c.1 : ℝ) < d := by
    exact_mod_cast (_root_.YoungDiagram.lt_colLen_zero_of_mem hc).trans_le hd
  linarith only [hr,show (0 : ℝ) ≤ c.2 by positivity]

private theorem binaryDiagramQuantumHookProduct_pos (β : ℝ) (μ : _root_.YoungDiagram) :
    0 < binaryDiagramQuantumHookProduct β μ := by
  unfold binaryDiagramQuantumHookProduct
  exact Finset.prod_pos fun c _ ↦ binaryQuantum_pos
    (by exact_mod_cast _root_.YoungDiagram.hookLength_pos μ c)

/-- The true color-one factor and the zero-color factor give the exact
single-corner ratio used along a Pieri path. -/
theorem binaryFirstColorWeight_erase_ratio {β : ℝ} {d n s : ℕ} {μ : _root_.YoungDiagram}
    {c : ℕ × ℕ} (hc : μ.IsCorner c) (hd : μ.colLen 0 ≤ d) (hn : s+μ.card ≤ n) :
    let ν := μ.erase c
    let y := ((n-(s+ν.card) : ℕ) : ℝ)
    let z := (d : ℝ)+y
    let x := (d : ℝ)+c.2-c.1
    binaryFirstColorWeight β d n s ν/binaryFirstColorWeight β d n s μ =
      (binaryDiagramQuantumHookProduct β μ/binaryDiagramQuantumHookProduct β ν)/
        (binaryQuantum β x*binaryQuantum β y/binaryQuantum β z) := by
  intro ν y z x
  have hν := hc.card_erase
  have hy : 0 < y := by
    dsimp [y,ν]
    exact_mod_cast (show 0 < n-(s+(μ.erase c).card) by omega)
  have hx : 0 < x := by
    have hR : (c.1 : ℝ) < d := by exact_mod_cast hc.fst_lt_colLen_zero.trans_le hd
    dsimp [x]
    linarith only [hR,show (0 : ℝ) ≤ c.2 by positivity]
  have hz : 0 < z := by dsimp [z]; positivity
  have hdν : ν.colLen 0 ≤ d := by
    rw [show ν.colLen 0 = _ from hc.colLen_erase]
    split_ifs <;> omega
  have hn' : n-(s+ν.card) = (n-(s+μ.card))+1 := by dsimp [ν]; omega
  have hy' : y = ((n-(s+μ.card) : ℕ) : ℝ)+1 := by
    dsimp [y]
    rw [hn',Nat.cast_add,Nat.cast_one]
  have hG : gaussianFactor β d (n-(s+ν.card)) =
      gaussianFactor β d (n-(s+μ.card))*(binaryQuantum β z/binaryQuantum β y) := by
    rw [hn',gaussianFactor_succ]
    dsimp only [z]
    rw [hy',add_assoc]
  have hN : binaryFirstColorNumerator β d μ =
      binaryFirstColorNumerator β d ν*binaryQuantum β x := by
    unfold binaryFirstColorNumerator
    rw [hc.cells_erase,Finset.prod_erase_mul _ _ ((_root_.YoungDiagram.mem_cells c).mpr hc.mem)]
  unfold binaryFirstColorWeight
  rw [hG,hN]
  have hnum := (binaryFirstColorNumerator_pos (β := β) hdν).ne'
  have hgauss := (gaussianFactor_pos β d (n-(s+μ.card))).ne'
  have hhν := (binaryDiagramQuantumHookProduct_pos β ν).ne'
  have hhμ := (binaryDiagramQuantumHookProduct_pos β μ).ne'
  have hqx := (binaryQuantum_pos (θ := β) hx).ne'
  have hqy := (binaryQuantum_pos (θ := β) hy).ne'
  have hqz := (binaryQuantum_pos (θ := β) hz).ne'
  field_simp [hnum,hgauss,hhν,hhμ,hqx,hqy,hqz]

private theorem binaryDiagramIntegerHookProduct_ratio_erase {μ : _root_.YoungDiagram}
    {c : ℕ × ℕ} (hc : μ.IsCorner c) :
    (∏ v ∈ μ.cells, (μ.hookLength v : ℝ))/
        (∏ v ∈ (μ.erase c).cells, ((μ.erase c).hookLength v : ℝ)) =
      (μ.card : ℝ)*(TauCeti.standardCount (μ.erase c) : ℝ)/(TauCeti.standardCount μ : ℝ) := by
  let ν := μ.erase c
  let H (T : _root_.YoungDiagram) : ℝ := ∏ d ∈ T.cells, (T.hookLength d : ℝ)
  let F (T : _root_.YoungDiagram) : ℝ := TauCeti.standardCount T
  have hf (T : _root_.YoungDiagram) : F T*H T = ((T.card.factorial : ℕ) : ℝ) := by
    unfold F H
    exact_mod_cast TauCeti.standardCount_mul_prod_hookLength T
  have hFμ : F μ ≠ 0 := by
    intro hf₀
    have h := hf μ
    rw [hf₀,zero_mul] at h
    exact_mod_cast (Nat.factorial_pos μ.card).ne' (by exact_mod_cast h.symm)
  have hHν : H ν ≠ 0 := (Finset.prod_pos fun d _ ↦
    (show (0 : ℝ) < ν.hookLength d by exact_mod_cast _root_.YoungDiagram.hookLength_pos ν d)).ne'
  have hcard : μ.card = ν.card+1 := hc.card_erase.symm
  have he := hf μ
  rw [hcard,Nat.factorial_succ,Nat.cast_mul,← hf ν,← hcard] at he
  change H μ/H ν = (μ.card : ℝ)*F ν/F μ
  exact (div_eq_div_iff hHν hFμ).2 (by linarith only [he])

/-- A one-corner Pieri move gains a factor proportional to the binary
scale, up to the exact standard-tableau weight and quantum-hook error. -/
theorem binaryFirstColorWeight_erase_ratio_le :
    ∃ A : ℝ, 0 < A ∧ ∀ {β M B E : ℝ} {d n s : ℕ} {μ : _root_.YoungDiagram}
      {c : ℕ × ℕ}, 0 ≤ β → 0 < M → 0 ≤ B → β*M ≤ B → 0 ≤ E →
      μ.IsCorner c → μ.colLen 0 ≤ d → s+μ.card ≤ n → β*(μ.card : ℝ) ≤ 2 →
      let ν := μ.erase c
      let y := ((n-(s+ν.card) : ℕ) : ℝ)
      let z := (d : ℝ)+y
      let x := (d : ℝ)+c.2-c.1
      M ≤ z → z ≤ 4*x → z ≤ 4*y → β*(z-x-y) ≤ E →
      binaryFirstColorWeight β d n s ν/binaryFirstColorWeight β d n s μ ≤
        (Real.exp (A*(μ.card : ℝ)^2*β^2)*
          ((μ.card : ℝ)*(TauCeti.standardCount ν : ℝ)/(TauCeti.standardCount μ : ℝ)))/
          (M*Real.exp (-E/2)/(16*(1+B))) := by
  obtain ⟨A,hA,hHook⟩ := binaryDiagramQuantumHookProduct_ratio_le
  refine ⟨A,hA,?_⟩
  intro β M B E d n s μ c hβ hM hB hβM hE hc hd hn hsmall ν y z x hMz hx hy hgap
  rw [binaryFirstColorWeight_erase_ratio hc hd hn]
  have hh := hHook hβ hsmall hc
  rw [binaryDiagramIntegerHookProduct_ratio_erase hc] at hh
  have hG := binaryQuantum_growth_lower hβ hM hMz hx hy hB hβM hE hgap
  exact div_le_div₀ (by positivity) hh (by positivity) hG

private noncomputable def binaryFiniteColorWeight {K : ℕ} (β : ℝ) (d : ℕ)
    (rows : BinarySmallShapes K) (v : Fin K) : ℝ :=
  ∏ i : Fin K, ∏ c ∈ Finset.range (rows v i),
    binaryQuantum β ((d : ℝ)-((v.val : ℝ)+i.val-c))/
      binaryQuantum β (binaryHookLength (rows v) i c : ℝ)

noncomputable def binaryHigherColorWeight {K : ℕ} (β : ℝ) (d : ℕ)
    (rows : BinarySmallShapes (K+1)) : ℝ :=
  ∏ v : Fin K, binaryFiniteColorWeight β d rows v.succ

private theorem binaryFiniteColorWeight_pos {K d : ℕ} (hd : 2*K ≤ d) (β : ℝ)
    (rows : BinarySmallShapes K) (v : Fin K) : 0 < binaryFiniteColorWeight β d rows v := by
  unfold binaryFiniteColorWeight
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro c hc
  have hD : (2 : ℝ)*K ≤ d := by exact_mod_cast hd
  have hv : (v.val : ℝ) < K := by exact_mod_cast v.isLt
  have hi : (i.val : ℝ) < K := by exact_mod_cast i.isLt
  exact div_pos (binaryQuantum_pos (by linarith only [hD,hv,hi,show (0 : ℝ) ≤ c by positivity]))
    (binaryQuantum_pos (by exact_mod_cast binaryHookLength_pos (Finset.mem_range.mp hc)))

private theorem binaryHigherColorWeight_pos {K d : ℕ} (hd : 2*(K+1) ≤ d) (β : ℝ)
    (rows : BinarySmallShapes (K+1)) : 0 < binaryHigherColorWeight β d rows :=
  Finset.prod_pos (fun v _ ↦ binaryFiniteColorWeight_pos hd β rows v.succ)

private theorem binaryFiniteColorWeight_zero_eq {K : ℕ} (β : ℝ) (d : ℕ)
    (rows : BinarySmallShapes (K+1)) (hs : Antitone (rows 0)) :
    let μ := binaryDiagramOfRows (rows 0) hs
    binaryFiniteColorWeight β d rows 0 =
      binaryFirstColorNumerator β d μ/binaryDiagramQuantumHookProduct β μ := by
  intro μ
  unfold binaryFirstColorNumerator binaryDiagramQuantumHookProduct
  rw [← Finset.prod_div_distrib,
    _root_.YoungDiagram.prod_cells_eq_prod_range μ (colLen_zero_binaryDiagramOfRows_le hs),
    ← Fin.prod_univ_eq_prod_range (fun i ↦ ∏ c ∈ Finset.range (μ.rowLen i),
      binaryQuantum β ((d : ℝ)+(c : ℝ)-i)/binaryQuantum β (μ.hookLength (i,c))) (K+1)]
  unfold binaryFiniteColorWeight
  apply Finset.prod_congr rfl
  intro i _
  rw [show μ.rowLen i = rows 0 i from rowLen_binaryDiagramOfRows hs i]
  apply Finset.prod_congr rfl
  intro c hc
  rw [← binaryHookLength_eq_diagram hs i (Finset.mem_range.mp hc)]
  simp only [Fin.val_zero,Nat.cast_zero,zero_add]
  rw [show (d : ℝ)-((i.val : ℝ)-c) = d+c-i.val by ring]

/-- At the real point the actual common head factor splits into the
first color, the shifted Gaussian block, and the remaining colors. -/
theorem binaryCommonHeadValue_real_eq_firstColorWeight {K d n : ℕ} (hd : 2*(K+1) ≤ d)
    {m : Fin (K+1) → ℕ} {rows : BinarySmallShapes (K+1)} (hrows : rows ∈ binarySmallShapeSet m)
    {β : ℝ} (hβ : 0 ≤ β) :
    let hs := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows (0 : Fin (K+1)))).2
    binaryCommonHeadValue d n m rows β 0 =
      ((binaryFirstColorWeight β d n (∑ v : Fin K, m v.succ) (binaryDiagramOfRows (rows 0) hs)*
        binaryHigherColorWeight β d rows : ℝ) : ℂ) := by
  intro hs
  unfold binaryCommonHeadValue
  rw [binaryCommonGroupedHeadFactor_eq_hookProduct hd hrows hβ]
  apply congrArg Complex.ofReal
  unfold binaryHookProduct
  rw [Fintype.prod_sigma]
  simp_rw [Fintype.prod_sigma]
  have hP (v : Fin (K+1)) : (∏ i : Fin (K+1), ∏ c : Fin (rows v i),
      binaryQuantum β ((d : ℝ)-binaryCommonCellShift (⟨v,i,c⟩ : BinaryCommonCells rows)) /
        binaryQuantum β (binaryCommonCellHook (⟨v,i,c⟩ : BinaryCommonCells rows))) =
      binaryFiniteColorWeight β d rows v := by
    unfold binaryFiniteColorWeight
    exact Finset.prod_congr rfl (fun i _ ↦ Fin.prod_univ_eq_prod_range
      (fun c ↦ binaryQuantum β ((d : ℝ)-((v.val : ℝ)+i.val-c))/
        binaryQuantum β (binaryHookLength (rows v) i c : ℝ)) _)
  simp_rw [hP]
  rw [Fin.prod_univ_succ, binaryFiniteColorWeight_zero_eq β d rows hs]
  unfold binaryFirstColorWeight binaryHigherColorWeight
  have hCard : (binaryDiagramOfRows (rows 0) hs).card = m 0 := by
    rw [card_binaryDiagramOfRows]
    exact (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows (0 : Fin (K+1)))).1
  rw [hCard,Fin.sum_univ_succ,add_comm (m 0)]
  ring

/-- When only the first positive color changes, the remaining actual
real head factors cancel from the quotient. -/
theorem binaryCommonHeadValue_real_ratio_firstColor {K d n : ℕ} (hd : 2*(K+1) ≤ d)
    {m₀ m₁ : Fin (K+1) → ℕ} {rows₀ rows₁ : BinarySmallShapes (K+1)}
    (hrows₀ : rows₀ ∈ binarySmallShapeSet m₀) (hrows₁ : rows₁ ∈ binarySmallShapeSet m₁)
    (hSame : ∀ v : Fin K, rows₀ v.succ = rows₁ v.succ) {β : ℝ} (hβ : 0 ≤ β) :
    let h₀ := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₀ (0 : Fin (K+1)))).2
    let h₁ := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₁ (0 : Fin (K+1)))).2
    let ν := binaryDiagramOfRows (rows₀ 0) h₀
    let μ := binaryDiagramOfRows (rows₁ 0) h₁
    let s := ∑ v : Fin K, m₁ v.succ
    (binaryCommonHeadValue d n m₀ rows₀ β 0).re/(binaryCommonHeadValue d n m₁ rows₁ β 0).re =
      binaryFirstColorWeight β d n s ν/binaryFirstColorWeight β d n s μ := by
  intro h₀ h₁ ν μ s
  have hm (v : Fin K) : m₀ v.succ = m₁ v.succ := by
    have h0 := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₀ v.succ)).1
    have h1 := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₁ v.succ)).1
    rw [← h0,← h1,hSame v]
  have hsum : (∑ v : Fin K, m₀ v.succ) = s := Finset.sum_congr rfl (fun v _ ↦ hm v)
  have hHigher : binaryHigherColorWeight β d rows₀ = binaryHigherColorWeight β d rows₁ := by
    unfold binaryHigherColorWeight
    apply Finset.prod_congr rfl
    intro v _
    simp only [binaryFiniteColorWeight,hSame v]
  rw [binaryCommonHeadValue_real_eq_firstColorWeight hd hrows₀ hβ,
    binaryCommonHeadValue_real_eq_firstColorWeight hd hrows₁ hβ]
  simp only [Complex.ofReal_re]
  rw [hsum,hHigher,mul_div_mul_right _ _ (binaryHigherColorWeight_pos hd β rows₁).ne']

/-- The real ratio of two actual common head factors related by one
color-one corner has the bound used at every step of a Pieri path. -/
theorem binaryCommonHeadValue_real_erase_ratio_le :
    ∃ A : ℝ, 0 < A ∧ ∀ {K d n : ℕ}, 2*(K+1) ≤ d →
      ∀ {m₀ m₁ : Fin (K+1) → ℕ} {rows₀ rows₁ : BinarySmallShapes (K+1)}
        (hrows₀ : rows₀ ∈ binarySmallShapeSet m₀) (hrows₁ : rows₁ ∈ binarySmallShapeSet m₁),
      (∀ v : Fin K, rows₀ v.succ = rows₁ v.succ) →
      ∀ {β M B E : ℝ}, 0 ≤ β → 0 < M → 0 ≤ B → β*M ≤ B → 0 ≤ E →
      ∀ c : ℕ × ℕ,
      let h₀ := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₀ (0 : Fin (K+1)))).2
      let h₁ := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₁ (0 : Fin (K+1)))).2
      let ν := binaryDiagramOfRows (rows₀ 0) h₀
      let μ := binaryDiagramOfRows (rows₁ 0) h₁
      let s := ∑ v : Fin K, m₁ v.succ
      let y := ((n-(s+ν.card) : ℕ) : ℝ)
      let z := (d : ℝ)+y
      let x := (d : ℝ)+c.2-c.1
      μ.IsCorner c → ν = μ.erase c → (∑ v, m₁ v) ≤ n → β*(μ.card : ℝ) ≤ 2 →
      M ≤ z → z ≤ 4*x → z ≤ 4*y → β*(z-x-y) ≤ E →
      (binaryCommonHeadValue d n m₀ rows₀ β 0).re/(binaryCommonHeadValue d n m₁ rows₁ β 0).re ≤
        (Real.exp (A*(μ.card : ℝ)^2*β^2)*
          ((μ.card : ℝ)*(TauCeti.standardCount ν : ℝ)/(TauCeti.standardCount μ : ℝ)))/
          (M*Real.exp (-E/2)/(16*(1+B))) := by
  obtain ⟨A,hA,hWeight⟩ := binaryFirstColorWeight_erase_ratio_le
  refine ⟨A,hA,?_⟩
  intro K d n hd m₀ m₁ rows₀ rows₁ hrows₀ hrows₁ hSame β M B E hβ hM hB hβM hE c
    h₀ h₁ ν μ s y z x hc hEq hn hsmall hMz hx hy hgap
  rw [binaryCommonHeadValue_real_ratio_firstColor hd hrows₀ hrows₁ hSame hβ]
  have hD : μ.colLen 0 ≤ d := (colLen_zero_binaryDiagramOfRows_le h₁).trans (by omega)
  have hC : μ.card = m₁ 0 := (card_binaryDiagramOfRows h₁).trans
    (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₁ (0 : Fin (K+1)))).1
  have hN : s+μ.card ≤ n := by
    rw [hC,add_comm]
    exact (Fin.sum_univ_succ m₁ ▸ hn)
  have hy' : y = ((n-(s+(μ.erase c).card) : ℕ) : ℝ) := by dsimp [y]; rw [hEq]
  have hZ' : z = (d : ℝ)+((n-(s+(μ.erase c).card) : ℕ) : ℝ) := by rw [show z = d+y from rfl,hy']
  have h := hWeight hβ hM hB hβM hE hc hD hN hsmall
    (hZ' ▸ hMz) (hZ' ▸ hx) (hZ' ▸ hy' ▸ hy) (hZ' ▸ hy' ▸ hgap)
  simpa only [← hEq] using h

end Foulkes.FixedScale
