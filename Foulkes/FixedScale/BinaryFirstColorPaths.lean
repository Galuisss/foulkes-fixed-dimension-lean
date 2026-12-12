import Foulkes.FixedScale.BinaryFirstColorGrowth

open scoped BigOperators

namespace Foulkes.FixedScale

private theorem diagramStandardCount_pos (μ : _root_.YoungDiagram) : 0 < TauCeti.standardCount μ := by
  have h := TauCeti.standardCount_mul_prod_hookLength μ
  by_contra! h₀
  rw [Nat.eq_zero_of_le_zero h₀,zero_mul] at h
  exact (Nat.factorial_pos _).ne' h.symm

private theorem diagram_colLen_le_card (μ : _root_.YoungDiagram) : μ.colLen 0 ≤ μ.card := by
  rw [_root_.YoungDiagram.colLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

private theorem binaryFirstColorWeight_pos' {d n s : ℕ} (β : ℝ) (μ : _root_.YoungDiagram)
    (hd : μ.card ≤ d) : 0 < binaryFirstColorWeight β d n s μ := by
  unfold binaryFirstColorWeight binaryFirstColorNumerator binaryDiagramQuantumHookProduct
  have hN : 0 < ∏ c ∈ μ.cells, binaryQuantum β ((d : ℝ)+c.2-c.1) := by
    apply Finset.prod_pos
    intro c hc
    have hR : (c.1 : ℝ) < d := by exact_mod_cast
      (_root_.YoungDiagram.lt_colLen_zero_of_mem hc).trans_le ((diagram_colLen_le_card μ).trans hd)
    exact binaryQuantum_pos (by linarith only [hR,show (0 : ℝ) ≤ c.2 by positivity])
  have hD : 0 < ∏ c ∈ μ.cells, binaryQuantum β (μ.hookLength c) :=
    Finset.prod_pos fun c _ ↦ binaryQuantum_pos (by exact_mod_cast _root_.YoungDiagram.hookLength_pos μ c)
  exact div_pos (mul_pos (gaussianFactor_pos _ _ _) hN) hD

/-- With the two binary degrees comparable, each single corner
movement has the same upper bound in terms of the scale and tail size. -/
theorem binaryFirstColorWeight_uniform_erase_ratio_le (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K d n s : ℕ}, 4*K ≤ d → 4*K ≤ n → d ≤ 2*n → n ≤ 2*d →
      ∀ {β M : ℝ}, 0 ≤ β → 0 < M → M ≤ d → β*M ≤ B → β*(K : ℝ) ≤ 2 →
      ∀ {μ : _root_.YoungDiagram} {c : ℕ × ℕ}, s+μ.card ≤ K → μ.IsCorner c →
      binaryFirstColorWeight β d n s (μ.erase c)/binaryFirstColorWeight β d n s μ ≤
        (C*(K : ℝ)/M)*((TauCeti.standardCount (μ.erase c) : ℝ)/(TauCeti.standardCount μ : ℝ)) := by
  obtain ⟨A,hA,hOne⟩ := binaryFirstColorWeight_erase_ratio_le
  let C := 16*(1+B)*Real.exp (4*A+1)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro K d n s hd hn hdn hnd β M hβ hM hMd hβM hβK μ c hK hc
  let ν := μ.erase c
  let y := ((n-(s+ν.card) : ℕ) : ℝ)
  let z := (d : ℝ)+y
  let x := (d : ℝ)+c.2-c.1
  have hcard := hc.card_erase
  have hνK : s+ν.card ≤ K := by dsimp [ν]; omega
  have hμd : μ.colLen 0 ≤ d := (diagram_colLen_le_card μ).trans (by omega)
  have hμn : s+μ.card ≤ n := by omega
  have hμK : (μ.card : ℝ) ≤ K := by exact_mod_cast (show μ.card ≤ K by omega)
  have hβμ : β*(μ.card : ℝ) ≤ 2 := (mul_le_mul_of_nonneg_left hμK hβ).trans hβK
  have hY : y = (n : ℝ)-((s+ν.card : ℕ) : ℝ) := by
    unfold y
    exact Nat.cast_sub (by omega)
  have hn₀ : (4 : ℝ)*K ≤ n := by exact_mod_cast hn
  have hd₀ : (4 : ℝ)*K ≤ d := by exact_mod_cast hd
  have hdn₀ : (d : ℝ) ≤ 2*n := by exact_mod_cast hdn
  have hnd₀ : (n : ℝ) ≤ 2*d := by exact_mod_cast hnd
  have hs₀ : ((s+ν.card : ℕ) : ℝ) ≤ K := by exact_mod_cast hνK
  have hy₁ : (n : ℝ)-K ≤ y := by rw [hY]; linarith only [hs₀]
  have hy₂ : y ≤ n := by unfold y; exact_mod_cast Nat.sub_le n (s+ν.card)
  have hcK : (c.1 : ℝ) ≤ K := by
    exact_mod_cast (hc.fst_lt_colLen_zero.le.trans ((diagram_colLen_le_card μ).trans (show μ.card ≤ K by omega)))
  have hx : (d : ℝ)-K ≤ x := by dsimp [x]; linarith only [hcK,show (0 : ℝ) ≤ c.2 by positivity]
  have hMz : M ≤ z := hMd.trans (le_add_of_nonneg_right (by unfold y; positivity))
  have hzx : z ≤ 4*x := by dsimp [z]; linarith only [hy₂,hnd₀,hx,hd₀]
  have hzy : z ≤ 4*y := by dsimp [z]; linarith only [hy₁,hdn₀,hn₀]
  have hδ : β*(z-x-y) ≤ 2 := by
    have he : z-x-y = (c.1 : ℝ)-c.2 := by dsimp [z,x]; ring
    rw [he]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hcK,show (0 : ℝ) ≤ c.2 by positivity]) hβ).trans hβK
  refine (hOne hβ hM hB hβM (show (0 : ℝ) ≤ 2 by norm_num) hc hμd hμn hβμ hMz hzx hzy hδ).trans ?_
  let T := (TauCeti.standardCount ν : ℝ)/(TauCeti.standardCount μ : ℝ)
  have hT : 0 ≤ T := by unfold T; positivity
  have hE : Real.exp (A*(μ.card : ℝ)^2*β^2) ≤ Real.exp (4*A) := by
    apply Real.exp_le_exp.mpr
    have hh := pow_le_pow_left₀ (mul_nonneg hβ (by positivity)) hβμ 2
    have hk := mul_le_mul_of_nonneg_left hh hA.le
    nlinarith only [hk]
  calc
    _ ≤ (Real.exp (4*A)*((K : ℝ)*T))/(M*Real.exp (-2/2)/(16*(1+B))) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [mul_div_assoc (μ.card : ℝ)]
      exact mul_le_mul hE (mul_le_mul_of_nonneg_right hμK hT) (by positivity) (Real.exp_pos _).le
    _ = _ := by
      unfold C T ν
      rw [Real.exp_add,show -(2 : ℝ)/2 = -(1 : ℝ) by norm_num,Real.exp_neg]
      field_simp

/-- The actual color-one and zero-color products accumulate the
one-box bound along a Young path of any fixed length. -/
theorem binaryFirstColorWeight_ratio_le_of_le (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K d n s : ℕ}, 4*K ≤ d → 4*K ≤ n → d ≤ 2*n → n ≤ 2*d →
      ∀ {β M : ℝ}, 0 ≤ β → 0 < M → M ≤ d → β*M ≤ B → β*(K : ℝ) ≤ 2 →
      ∀ {μ ν : _root_.YoungDiagram} {p : ℕ}, s+μ.card ≤ K → ν ≤ μ → ν.card+p = μ.card →
      binaryFirstColorWeight β d n s ν/binaryFirstColorWeight β d n s μ ≤
        (C*(K : ℝ)/M)^p*((TauCeti.standardCount ν : ℝ)/(TauCeti.standardCount μ : ℝ)) := by
  obtain ⟨C,hC,hOne⟩ := binaryFirstColorWeight_uniform_erase_ratio_le B hB
  refine ⟨C,hC,?_⟩
  intro K d n s hd hn hdn hnd β M hβ hM hMd hβM hβK μ ν p hK hle hc
  let R := C*(K : ℝ)/M
  let W := binaryFirstColorWeight β d n s
  let F (T : _root_.YoungDiagram) : ℝ := TauCeti.standardCount T
  have hW (T : _root_.YoungDiagram) (hT : s+T.card ≤ K) : 0 < W T :=
    binaryFirstColorWeight_pos' β T (by omega)
  have hF (T : _root_.YoungDiagram) : 0 < F T := by
    unfold F
    exact_mod_cast diagramStandardCount_pos T
  change W ν/W μ ≤ R^p*(F ν/F μ)
  induction p generalizing μ with
  | zero =>
    have he : μ = ν := _root_.YoungDiagram.ext ((Finset.eq_of_subset_of_card_le hle (by simpa using hc.ge)).symm)
    subst μ
    rw [pow_zero,one_mul,div_self (hW ν hK).ne',div_self (hF ν).ne']
  | succ p ih =>
    obtain ⟨c,hcorner,hNot⟩ := youngDiagram_exists_corner_outside (by omega : ν.card < μ.card)
    let T := μ.erase c
    have hTcard : T.card+1 = μ.card := hcorner.card_erase
    have hK' : s+T.card ≤ K := by omega
    have hKν : s+ν.card ≤ K := by omega
    have hle' : ν ≤ T := by
      intro d hd'
      exact hcorner.mem_erase_iff.mpr ⟨hle hd',fun he ↦ hNot (he ▸ hd')⟩
    have hrec := ih hK' hle' (by omega)
    have hStep := hOne hd hn hdn hnd hβ hM hMd hβM hβK hK hcorner
    calc
      _ = (W ν/W T)*(W T/W μ) := by field_simp [(hW T hK').ne']
      _ ≤ (R^p*(F ν/F T))*(R*(F T/F μ)) := mul_le_mul hrec hStep
        (div_nonneg (hW T hK').le (hW μ hK).le) (by positivity)
      _ = _ := by rw [pow_succ]; field_simp [(hF T).ne']

/-- Along a full sequence of color-one additions, the actual real
head ratio accumulates exactly the Young tableau weight ratio. -/
theorem binaryCommonHeadValue_real_ratio_firstColor_le (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K d n p i j : ℕ}, 4*(K+1) ≤ d → 4*(K+1) ≤ n → d ≤ 2*n → n ≤ 2*d →
      ∀ {m₀ m₁ : Fin (K+1) → ℕ} {rows₀ rows₁ : BinarySmallShapes (K+1)},
      m₁ ∈ binarySmallCountSet (K+1) i j →
      ∀ (hrows₀ : rows₀ ∈ binarySmallShapeSet m₀) (hrows₁ : rows₁ ∈ binarySmallShapeSet m₁),
      (∀ v : Fin K, rows₀ v.succ = rows₁ v.succ) → rows₀ 0 ≤ rows₁ 0 → m₀ 0+p=m₁ 0 →
      ∀ {β M : ℝ}, 0 ≤ β → 0 < M → M ≤ d → β*M ≤ B → β*((K+1 : ℕ) : ℝ) ≤ 2 →
      let h₀ := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₀ (0 : Fin (K+1)))).2
      let h₁ := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₁ (0 : Fin (K+1)))).2
      (binaryCommonHeadValue d n m₀ rows₀ β 0).re/(binaryCommonHeadValue d n m₁ rows₁ β 0).re ≤
        (C*((K+1 : ℕ) : ℝ)/M)^p*((binaryStandardCount ⟨rows₀ 0,h₀⟩ : ℝ)/
          (binaryStandardCount ⟨rows₁ 0,h₁⟩ : ℝ)) := by
  obtain ⟨C,hC,h⟩ := binaryFirstColorWeight_ratio_le_of_le B hB
  refine ⟨C,hC,?_⟩
  intro K d n p i j hd hn hdn hnd m₀ m₁ rows₀ rows₁ hm₁ hrows₀ hrows₁ hSame hle hp β M hβ hM hMd hβM hβK h₀ h₁
  rw [binaryCommonHeadValue_real_ratio_firstColor (by omega : 2*(K+1) ≤ d) hrows₀ hrows₁ hSame hβ]
  let ν := binaryDiagramOfRows (rows₀ 0) h₀
  let μ := binaryDiagramOfRows (rows₁ 0) h₁
  let s := ∑ v : Fin K, m₁ v.succ
  have hμ : μ.card = m₁ 0 := (card_binaryDiagramOfRows h₁).trans
    (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₁ (0 : Fin (K+1)))).1
  have hν : ν.card = m₀ 0 := (card_binaryDiagramOfRows h₀).trans
    (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₀ (0 : Fin (K+1)))).1
  have hLip : s+μ.card ≤ K+1 := by
    rw [hμ,add_comm,← Fin.sum_univ_succ m₁]
    exact (binaryWeightedCounts_ge_total m₁).trans (by
      have hW := (Finset.mem_filter.mp hm₁).2
      omega)
  have hsize : ν.card+p = μ.card := by rw [hν,hμ,hp]
  have hincl : ν ≤ μ := (binaryDiagramOfRows_le_iff h₀ h₁).mpr hle
  exact h hd hn hdn hnd hβ hM hMd hβM hβK hLip hincl hsize

end Foulkes.FixedScale
