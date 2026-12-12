import Foulkes.FixedScale.BinaryFirstColorGrowth
import Foulkes.FixedScale.BinaryTableauHook
import Foulkes.FixedScale.BinaryZeroTilt

open scoped BigOperators

namespace Foulkes.FixedScale

private theorem gaussianFactor_eq_full_mul_slots (β : ℝ) (d : ℕ) {n l : ℕ} (hl : l ≤ n) :
    gaussianFactor β d (n-l) = gaussianFactor β d n*
      ∏ j ∈ Finset.range l, binaryQuantum β ((n : ℝ)-j)/binaryQuantum β ((d : ℝ)+n-j) := by
  let f (j : ℕ) := binaryQuantum β ((d : ℝ)+j+1)/binaryQuantum β ((j : ℝ)+1)
  have hG : gaussianFactor β d n = gaussianFactor β d (n-l)*
      ∏ j ∈ Finset.range l, binaryQuantum β ((d : ℝ)+n-j)/binaryQuantum β ((n : ℝ)-j) := by
    calc
      _ = gaussianFactor β d (n-l+l) := by rw [Nat.sub_add_cancel hl]
      _ = gaussianFactor β d (n-l)*(∏ j ∈ Finset.range l, f ((n-l)+j)) := by
        unfold gaussianFactor f
        rw [Finset.prod_range_add]
      _ = _ := by
        rw [← Finset.prod_range_reflect (fun j ↦ binaryQuantum β ((d : ℝ)+n-j)/binaryQuantum β ((n : ℝ)-j)) l]
        congr 1
        refine Finset.prod_congr rfl (fun j hj ↦ ?_)
        have hj' := Finset.mem_range.mp hj
        unfold f
        have h : ((n-l : ℕ) : ℝ)+(j : ℝ)+1 = (n : ℝ)-((l-1-j : ℕ) : ℝ) := by
          rw [Nat.cast_sub hl,Nat.cast_sub (by omega : j ≤ l-1),Nat.cast_sub (by omega : 1 ≤ l),Nat.cast_one]
          ring
        simp only [Nat.cast_add]
        rw [h,show (d : ℝ)+(((n-l : ℕ) : ℝ)+j)+1 = (d : ℝ)+n-((l-1-j : ℕ) : ℝ) by
          linarith only [h]]

  have hprod (j : ℕ) (hj : j ∈ Finset.range l) : 0 < binaryQuantum β ((n : ℝ)-j) := by
    have hj' : (j : ℝ) < n := by exact_mod_cast (Finset.mem_range.mp hj).trans_le hl
    exact binaryQuantum_pos (sub_pos.mpr hj')
  have hdprod (j : ℕ) (hj : j ∈ Finset.range l) : 0 < binaryQuantum β ((d : ℝ)+n-j) := by
    have hj' : (j : ℝ) < n := by exact_mod_cast (Finset.mem_range.mp hj).trans_le hl
    exact binaryQuantum_pos (by linarith only [hj',show (0 : ℝ) ≤ d by positivity])
  rw [hG,mul_assoc,← Finset.prod_mul_distrib]
  simp only [show (∏ j ∈ Finset.range l,
      (binaryQuantum β ((d : ℝ)+n-j)/binaryQuantum β ((n : ℝ)-j)*
        (binaryQuantum β ((n : ℝ)-j)/binaryQuantum β ((d : ℝ)+n-j)))) = 1 by
      refine Finset.prod_eq_one (fun j hj ↦ ?_)
      field_simp [(hprod j hj).ne',(hdprod j hj).ne'],mul_one]

/-- The actual real common head is its unshifted Gaussian times one
combined numerator and zero-color factor for each occupied slot. -/
theorem binaryCommonHeadValue_eq_full_zero_product {K d n : ℕ} (hd : 2*K ≤ d)
    {m : Fin K → ℕ} {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    (hl : (∑ v, m v) ≤ n) {β : ℝ} (hβ : 0 ≤ β) :
    let slot (s : BinaryCommonCells rows) := ((binaryCommonRowMajor hrows s).val : ℝ)
    (binaryCommonHeadValue d n m rows β 0).re = gaussianFactor β d n*
      ∏ s : BinaryCommonCells rows,
        ((binaryQuantum β ((d : ℝ)-binaryCommonCellShift s)*binaryQuantum β ((n : ℝ)-slot s))/
          binaryQuantum β ((d : ℝ)+n-slot s))/binaryQuantum β (binaryCommonCellHook s) := by
  intro slot
  unfold binaryCommonHeadValue
  rw [binaryCommonGroupedHeadFactor_eq_hookProduct hd hrows hβ,Complex.ofReal_re]
  unfold binaryHookProduct
  rw [gaussianFactor_eq_full_mul_slots β d hl,mul_assoc,
    ← Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ binaryQuantum β ((n : ℝ)-j)/binaryQuantum β ((d : ℝ)+n-j)),
    ← Equiv.prod_comp (binaryCommonRowMajor hrows)
      (fun j ↦ binaryQuantum β ((n : ℝ)-j.val)/binaryQuantum β ((d : ℝ)+n-j.val)),
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl (fun s _ ↦ ?_)
  change (binaryQuantum β ((n : ℝ)-slot s)/binaryQuantum β ((d : ℝ)+n-slot s))*
    (binaryQuantum β ((d : ℝ)-binaryCommonCellShift s)/binaryQuantum β (binaryCommonCellHook s)) = _
  ring

/-- The product of all ordinary hooks in a common grouped term
satisfies the exact tableau-factorial identity color by color. -/
theorem binaryCommonHookProduct_mul_standardCounts {K : ℕ} {m : Fin K → ℕ}
    {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m) :
    (∏ s : BinaryCommonCells rows, binaryHookLength (rows s.1) s.2.1 s.2.2.val)*
      (∏ v : Fin K, binaryStandardCount ⟨rows v,
        (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows v)).2⟩) =
      ∏ v : Fin K, (m v).factorial := by
  rw [Fintype.prod_sigma]
  simp_rw [Fintype.prod_sigma]
  have h (v : Fin K) : (∏ i : Fin K, ∏ c : Fin (rows v i), binaryHookLength (rows v) i c.val) =
      binaryIntegerHookProduct (rows v) := by
    unfold binaryIntegerHookProduct
    exact Finset.prod_congr rfl (fun i _ ↦ Fin.prod_univ_eq_prod_range
      (fun c ↦ binaryHookLength (rows v) i c) _)
  simp_rw [h,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun v _ ↦ ?_)
  have hv := binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows v)
  rw [mul_comm,binaryStandardCount_mul_hookProduct (rows v) hv.2,hv.1]

/-- A real common head, divided by the same unshifted Gaussian in
every group, has a two-sided bound in terms of its number of occupied
slots and its ordinary hook product. -/
theorem binaryCommonHeadValue_real_slot_bounds (A B b : ℝ) (hA : 0 < A) (hB : 0 ≤ B) (hb : 0 < b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {K d n i j : ℕ}, 0 < K → 4*K ≤ d → 4*K ≤ n →
      d ≤ 2*n → n ≤ 2*d → ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ {rows : BinarySmallShapes K}, rows ∈ binarySmallShapeSet m →
      ∀ {β M : ℝ}, 0 ≤ β → 0 < M → M ≤ d → β*M ≤ B → β*(K : ℝ) ≤ 1 →
      (((d+n : ℕ) : ℝ) ≤ A*M ∨ b ≤ β*M) →
      let l := ∑ v, m v
      let H := ∏ s : BinaryCommonCells rows, binaryCommonCellHook s
      gaussianFactor β d n*((c*M)^l/H) ≤ (binaryCommonHeadValue d n m rows β 0).re ∧
      (binaryCommonHeadValue d n m rows β 0).re ≤ gaussianFactor β d n*((C*M)^l/H) := by
  obtain ⟨D,hD,hCorr⟩ := binaryQuantumHookCorrection_sub_le
  let c₀ := Real.exp (-1)/(16*(1+B))
  let c := c₀/Real.exp (4*D)
  let C := Real.exp 1*max A (1/b)
  have hc₀ : 0 < c₀ := by unfold c₀; positivity
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 < C := by unfold C; exact mul_pos (Real.exp_pos _) (hA.trans_le (le_max_left _ _))
  refine ⟨c,C,hc,hC,?_⟩
  intro K d n i j hK hd hn hdn hnd m hm rows hrows β M hβ hM hMd hβM hβK hscale l H
  have hl : l ≤ K := (binaryWeightedCounts_ge_total m).trans
    (by have hw := (Finset.mem_filter.mp hm).2; omega)
  have hln : l ≤ n := hl.trans (by omega)
  let slot (s : BinaryCommonCells rows) := ((binaryCommonRowMajor hrows s).val : ℝ)
  let x (s : BinaryCommonCells rows) := (d : ℝ)-binaryCommonCellShift s
  let y (s : BinaryCommonCells rows) := (n : ℝ)-slot s
  let z (s : BinaryCommonCells rows) := (d : ℝ)+n-slot s
  let J (s : BinaryCommonCells rows) := binaryQuantum β (x s)*binaryQuantum β (y s)/binaryQuantum β (z s)
  have hDn : (4 : ℝ)*K ≤ d := by exact_mod_cast hd
  have hNn : (4 : ℝ)*K ≤ n := by exact_mod_cast hn
  have hd' : (d : ℝ) ≤ 2*n := by exact_mod_cast hdn
  have hn' : (n : ℝ) ≤ 2*d := by exact_mod_cast hnd
  have hJK (s : BinaryCommonCells rows) : c₀*M ≤ J s ∧ J s ≤ C*M := by
    have hshift := abs_le.mp (binaryCommonCellShift_abs_le_tail hm hrows s)
    have hslot : slot s ≤ K := by
      unfold slot
      exact_mod_cast (binaryCommonRowMajor hrows s).isLt.le.trans hl
    have hslot₀ : 0 ≤ slot s := by unfold slot; positivity
    have hX : (d : ℝ)-K ≤ x s := by unfold x; linarith only [hshift.2]
    have hY : (n : ℝ)-K ≤ y s := by unfold y; linarith only [hslot]
    have hXK : x s ≤ (d : ℝ)+K := by unfold x; linarith only [hshift.1]
    have hY₀ : 0 < y s := by
      have hK' : (0 : ℝ) < K := by exact_mod_cast hK
      linarith only [hY,hNn,hK']
    have hX₀ : 0 < x s := by
      have hK' : (0 : ℝ) < K := by exact_mod_cast hK
      linarith only [hX,hDn,hK']
    have hZX : z s ≤ 4*x s := by unfold z; linarith only [hX,hDn,hn',hslot₀]
    have hZY : z s ≤ 4*y s := by unfold z; linarith only [hY,hNn,hd',hslot₀]
    have hXz : x s ≤ z s := by unfold z; linarith only [hXK,hslot,hNn]
    have hYz : y s ≤ z s := by unfold y z; linarith only [show (0 : ℝ) ≤ d by positivity]
    have hMz : M ≤ z s := by unfold z y at *; linarith only [hMd,hY₀]
    have hL : β*(z s-x s-y s) ≤ 2 := by
      rw [show z s-x s-y s=binaryCommonCellShift s by unfold z x y; ring]
      exact (mul_le_mul_of_nonneg_left hshift.2 hβ).trans (by linarith only [hβK])
    have hU : β*(x s+y s-z s) ≤ 2 := by
      rw [show x s+y s-z s= -binaryCommonCellShift s by unfold z x y; ring]
      exact (mul_le_mul_of_nonneg_left (by linarith only [hshift.1] : -binaryCommonCellShift s ≤ K) hβ).trans
        (by linarith only [hβK])
    have hor : x s ≤ A*M ∨ b ≤ β*M := hscale.imp (fun h ↦ by
      push_cast at h
      linarith only [h,hXK,hNn,show (0 : ℝ) ≤ K by positivity]) id
    have hLow := binaryQuantum_growth_lower hβ hM hMz hZX hZY hB hβM (by norm_num : 0 ≤ (2 : ℝ)) hL
    have hUp := binaryQuantum_growth_upper hβ hM hA hb (by norm_num : 0 ≤ (2 : ℝ)) hX₀ hY₀ hXz hYz hU hor
    exact ⟨(show c₀*M = M*Real.exp (-(2 : ℝ)/2)/(16*(1+B)) by
      unfold c₀
      rw [show -(2 : ℝ)/2 = -1 by norm_num]
      ring).le.trans hLow,
      by simpa only [C,J,show (2 : ℝ)/2 = 1 by norm_num] using hUp⟩
  have hHK (s : BinaryCommonCells rows) : binaryCommonCellHook s ≤ binaryQuantum β (binaryCommonCellHook s) ∧
      binaryQuantum β (binaryCommonCellHook s) ≤ Real.exp (4*D)*binaryCommonCellHook s := by
    let t := binaryCommonCellHook s
    have ht : 0 < t := binaryCommonCellHook_pos s
    have htK : t ≤ 2*K := by unfold t binaryCommonCellHook; exact_mod_cast binaryCommonHookLength_le_twice_tail hm hrows s
    have hβt : β*t ≤ 2 :=
      (mul_le_mul_of_nonneg_left htK hβ).trans (by nlinarith only [hβK])
    have hEd := hCorr hβ (show (0 : ℝ) ≤ 0 by norm_num) ht.le (le_refl t) hβt
    simp only [binaryQuantumHookCorrection_zero_arg,sub_zero] at hEd
    have hE' : binaryQuantumHookCorrection β t ≤ 4*D := by
      have ht2 := pow_le_pow_left₀ (mul_nonneg hβ ht.le) hβt 2
      have h := mul_le_mul_of_nonneg_left ht2 hD.le
      exact (le_abs_self _).trans (hEd.trans (by nlinarith only [h]))
    rw [binaryQuantum_eq_mul_exp_hookCorrection hβ ht]
    constructor
    · simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr (binaryQuantumHookCorrection_nonneg hβ ht.le)) ht.le)
    · rw [mul_comm (Real.exp (4*D)) t]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE') ht.le
  have hSL (s : BinaryCommonCells rows) : c*M/binaryCommonCellHook s ≤ J s/binaryQuantum β (binaryCommonCellHook s) := by
    have hpos := binaryCommonCellHook_pos s
    calc
      _ = (c₀*M)/(Real.exp (4*D)*binaryCommonCellHook s) := by unfold c; field_simp
      _ ≤ (c₀*M)/binaryQuantum β (binaryCommonCellHook s) :=
        div_le_div_of_nonneg_left (by positivity) (binaryQuantum_pos hpos) (hHK s).2
      _ ≤ _ := div_le_div_of_nonneg_right (hJK s).1 (binaryQuantum_pos hpos).le
  have hSU (s : BinaryCommonCells rows) : J s/binaryQuantum β (binaryCommonCellHook s) ≤
      C*M/binaryCommonCellHook s := by
    have hpos := binaryCommonCellHook_pos s
    exact (div_le_div_of_nonneg_right (hJK s).2 (binaryQuantum_pos hpos).le).trans
      (div_le_div_of_nonneg_left (by positivity) hpos (hHK s).1)
  have hprod (F : ℝ) : (∏ s : BinaryCommonCells rows, F/binaryCommonCellHook s) = F^l/H := by
    rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,binaryCommonCells_card hrows]
  have hHead : (binaryCommonHeadValue d n m rows β 0).re = gaussianFactor β d n*
      ∏ s : BinaryCommonCells rows, J s/binaryQuantum β (binaryCommonCellHook s) :=
    binaryCommonHeadValue_eq_full_zero_product (by omega) hrows hln hβ
  rw [hHead,← hprod (c*M),← hprod (C*M)]
  refine ⟨mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun s _ ↦ div_nonneg (mul_nonneg hc.le hM.le)
    (binaryCommonCellHook_pos s).le) (fun s _ ↦ hSL s))
    (gaussianFactor_pos _ _ _).le,mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun s _ ↦ ?_)
      (fun s _ ↦ hSU s)) (gaussianFactor_pos _ _ _).le⟩
  exact (div_nonneg (mul_nonneg hc.le hM.le) (binaryCommonCellHook_pos s).le).trans (hSL s)

/-- Relative to a full degree-one principal group, an arbitrary
common head loses one power of the binary scale per missing slot. -/
theorem binaryCommonHeadValue_real_ratio_full_slots (A B b : ℝ) (hA : 0 < A) (hB : 0 ≤ B) (hb : 0 < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ {K d n i j : ℕ}, 0 < K → 4*K ≤ d → 4*K ≤ n →
      d ≤ 2*n → n ≤ 2*d → ∀ {m m₀ : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      m₀ ∈ binarySmallCountSet K 0 0 → (∑ v, m₀ v) = K →
      ∀ {rows rows₀ : BinarySmallShapes K}, rows ∈ binarySmallShapeSet m → rows₀ ∈ binarySmallShapeSet m₀ →
      ∀ {β M : ℝ}, 0 ≤ β → 0 < M → M ≤ d → β*M ≤ B → β*(K : ℝ) ≤ 1 →
      (((d+n : ℕ) : ℝ) ≤ A*M ∨ b ≤ β*M) →
      let l := ∑ v, m v
      let H := ∏ s : BinaryCommonCells rows, binaryCommonCellHook s
      let H₀ := ∏ s : BinaryCommonCells rows₀, binaryCommonCellHook s
      (binaryCommonHeadValue d n m rows β 0).re/(binaryCommonHeadValue d n m₀ rows₀ β 0).re ≤
        D^K*(M^l/M^K)*(H₀/H) := by
  obtain ⟨c,C,hc,hC,h⟩ := binaryCommonHeadValue_real_slot_bounds A B b hA hB hb
  let D := max 1 C/c
  have hD : 0 < D := div_pos ((by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)) hc
  refine ⟨D,hD,?_⟩
  intro K d n i j hK hd hn hdn hnd m m₀ hm hm₀ hl₀ rows rows₀ hrows hrows₀ β M hβ hM hMd hβM hβK
    hreg l H H₀
  have hl : l ≤ K := (binaryWeightedCounts_ge_total m).trans
    (by have hw := (Finset.mem_filter.mp hm).2; omega)
  have hH : 0 < H := Finset.prod_pos (fun s _ ↦ binaryCommonCellHook_pos s)
  have hH₀ : 0 < H₀ := Finset.prod_pos (fun s _ ↦ binaryCommonCellHook_pos s)
  let G := gaussianFactor β d n
  have hG : 0 < G := gaussianFactor_pos _ _ _
  have hU : (binaryCommonHeadValue d n m rows β 0).re ≤ G*((C*M)^l/H) :=
    (h hK hd hn hdn hnd hm hrows hβ hM hMd hβM hβK hreg).2
  have hL : G*((c*M)^K/H₀) ≤ (binaryCommonHeadValue d n m₀ rows₀ β 0).re := by
    have h' := (h hK hd hn hdn hnd hm₀ hrows₀ hβ hM hMd hβM hβK hreg).1
    rw [hl₀] at h'
    exact h'
  have hF : C^l/c^K ≤ D^K := by
    have hM' := pow_le_pow_right₀ (le_max_left 1 C) hl
    have h := (pow_le_pow_left₀ hC.le (le_max_right 1 C) l).trans hM'
    unfold D
    rw [div_pow]
    exact div_le_div_of_nonneg_right h (by positivity)
  calc
    _ ≤ (G*((C*M)^l/H))/(G*((c*M)^K/H₀)) := div_le_div₀ (by positivity) hU (by positivity) hL
    _ = (C^l/c^K)*(M^l/M^K)*(H₀/H) := by
      rw [mul_pow,mul_pow]
      field_simp [hG.ne',hc.ne',hM.ne',hH.ne',hH₀.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF (by positivity)) (by positivity)

noncomputable def binaryCommonTableauWeight {K : ℕ} {m : Fin K → ℕ} {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) : ℕ :=
  ∏ v : Fin K, binaryStandardCount ⟨rows v,
    (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows v)).2⟩

/-- The ordinary hook quotient in a short-term real comparison is
exactly the factorial ratio times the tableau-weight ratio. -/
theorem binaryCommonHookProduct_ratio_eq_tableau_weights {K : ℕ} {m m₀ : Fin K → ℕ}
    {rows rows₀ : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    (hrows₀ : rows₀ ∈ binarySmallShapeSet m₀) :
    ((∏ s : BinaryCommonCells rows₀, binaryCommonCellHook s)/∏ s : BinaryCommonCells rows, binaryCommonCellHook s) =
      ((∏ v, ((m₀ v).factorial : ℝ))/∏ v, ((m v).factorial : ℝ))*
        ((binaryCommonTableauWeight hrows : ℝ)/(binaryCommonTableauWeight hrows₀ : ℝ)) := by
  let H := ∏ s : BinaryCommonCells rows, binaryCommonCellHook s
  let H₀ := ∏ s : BinaryCommonCells rows₀, binaryCommonCellHook s
  let F : ℝ := binaryCommonTableauWeight hrows
  let F₀ : ℝ := binaryCommonTableauWeight hrows₀
  have h : H*F = ∏ v, ((m v).factorial : ℝ) := by
    unfold H F binaryCommonCellHook binaryCommonTableauWeight
    exact_mod_cast binaryCommonHookProduct_mul_standardCounts hrows
  have h₀ : H₀*F₀ = ∏ v, ((m₀ v).factorial : ℝ) := by
    unfold H₀ F₀ binaryCommonCellHook binaryCommonTableauWeight
    exact_mod_cast binaryCommonHookProduct_mul_standardCounts hrows₀
  have hH : 0 < H := Finset.prod_pos (fun s _ ↦ binaryCommonCellHook_pos s)
  have hF : 0 < F := by
    unfold F binaryCommonTableauWeight
    exact_mod_cast (Finset.prod_pos (fun v _ ↦ binaryStandardCount_pos (rows v)
      (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows v)).2))
  have hF₀ : 0 < F₀ := by
    unfold F₀ binaryCommonTableauWeight
    exact_mod_cast (Finset.prod_pos (fun v _ ↦ binaryStandardCount_pos (rows₀ v)
      (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows₀ v)).2))
  change H₀/H = _*(F/F₀)
  rw [← h,← h₀]
  field_simp [hH.ne',hF.ne',hF₀.ne']

end Foulkes.FixedScale
