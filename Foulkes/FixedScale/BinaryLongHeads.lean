import Foulkes.FixedScale.BinaryFirstColorPaths
import Foulkes.FixedScale.BinaryVanishingDisplacement
import Foulkes.FixedScale.BinaryTermWeights
import Foulkes.FixedScale.BinaryPrincipalLocal

open scoped BigOperators

namespace Foulkes.FixedScale

open Parts

/-- The real target head dominates the source head for every
long term, including exact equality when the displacement vanishes. -/
theorem binaryCommonHeadValue_norm_swap_le {K a b i j : ℕ} (hK : 0 < K) (ha : 2*K ≤ a) (hab : a < b)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j) {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) (hlong : 9*K ≤ 10*(∑ v, m v)) {β : ℝ} (hβ : 0 ≤ β) :
    ‖binaryCommonHeadValue b a m rows β 0‖ ≤ ‖binaryCommonHeadValue a b m rows β 0‖ := by
  rcases (binaryCommonDisplacement_nonneg hK hm hrows hlong).eq_or_lt with hJ | hJ
  · rw [binaryCommonHeadValue_eq_of_displacement_eq_zero hK ha hab.le hm hrows hlong hJ.symm hβ]
  · have hlam : (∑ v, m v) ≤ a := (binaryWeightedCounts_ge_total m).trans
      (by have h := (Finset.mem_filter.mp hm).2; omega)
    have h := binaryCommonGroupedHeadFactor_strict_of_matching ha hab hrows hlam (binaryCommonRowMajor hrows)
      (fun s ↦ (binaryCommonRowMajor_shift_le hK hm hrows hlong s).1) hJ hβ
    have hQ := (binaryCommonHeadValue_at_real_eq_norm (b := b) hK ha hm hrows hβ).1
    have hF := (binaryCommonHeadValue_at_real_eq_norm (b := a) hK (ha.trans hab.le) hm hrows hβ).1
    change (binaryCommonHeadValue b a m rows β 0).re < (binaryCommonHeadValue a b m rows β 0).re at h
    rw [hQ,hF,Complex.ofReal_re,Complex.ofReal_re] at h
    exact h.le

/-- At the selected point of the endpoint, the two actual real head
factors of a long term are bounded by a single target principal head
times the tableau quotient and the slot cost. -/
theorem binaryLong_max_head_le (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K a b i j : ℕ} (hK : 0 < K), 4*K ≤ a → a < b → b ≤ 2*a →
      ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m),
      9*K ≤ 10*(∑ v, m v) →
      ∀ {σ : Fin K → ℕ} (hσ : σ ∈ binaryPartitionSet K (m ⟨0,hK⟩+i+j)), rows ⟨0,hK⟩ ≤ σ →
      ∀ {β M : ℝ}, 0 ≤ β → 0 < M → M ≤ a → β*M ≤ B → β*(K : ℝ) ≤ 2 →
      let m' := binaryUpdateFirstCounts hK m (i+j)
      let rows' := binaryUpdateFirstShapes hK rows σ
      let hρ := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows (⟨0,hK⟩ : Fin K))).2
      let hσ' := (binaryPartitionSet_mem_iff.mp hσ).2
      max ‖binaryCommonHeadValue a b m rows β 0‖ ‖binaryCommonHeadValue b a m rows β 0‖ ≤
        (C*(K : ℝ)/M)^(i+j)*
          ((binaryStandardCount ⟨rows ⟨0,hK⟩,hρ⟩ : ℝ)/(binaryStandardCount ⟨σ,hσ'⟩ : ℝ))*
          ‖binaryCommonHeadValue a b m' rows' β 0‖ := by
  obtain ⟨C,hC,h⟩ := binaryCommonHeadValue_real_ratio_firstColor_le B hB
  refine ⟨C,hC,?_⟩
  intro K a b i j hK
  cases K with
  | zero => omega
  | succ K =>
    intro ha hab hba m hm rows hrows hlong σ hσ hle β M hβ hM hMa hB' hBK m' rows' hρ hσ'
    obtain ⟨hm',hrows'⟩ := binaryUpdateFirst_mem hK hm hrows hσ
    have hSame (v : Fin K) : rows v.succ = rows' v.succ := by
      have hv : v.succ ≠ (⟨0,hK⟩ : Fin (K+1)) := Fin.succ_ne_zero v
      change rows v.succ = binaryUpdateFirstShapes hK rows σ v.succ
      rw [binaryUpdateFirstShapes,Function.update_of_ne hv]
    have hσe : rows' 0 = σ := Function.update_self _ _ _
    have hme : m 0+(i+j) = m' 0 := by
      change m ⟨0,hK⟩+(i+j) = Function.update m (⟨0,hK⟩ : Fin (K+1)) (m ⟨0,hK⟩+(i+j)) ⟨0,hK⟩
      rw [Function.update_self]
    have hRat := h ha (ha.trans hab.le) (by omega) hba hm' hrows hrows' hSame (hσe ▸ hle) hme hβ hM hMa hB' hBK
    dsimp only at hRat
    obtain ⟨hQ,_⟩ := binaryCommonHeadValue_at_real_eq_norm (b := b) hK (by omega : 2*(K+1) ≤ a) hm hrows hβ
    obtain ⟨hQ',hQ'pos⟩ := binaryCommonHeadValue_at_real_eq_norm (b := b) hK (by omega : 2*(K+1) ≤ a) hm' hrows' hβ
    rw [hQ,hQ',Complex.ofReal_re,Complex.ofReal_re] at hRat
    have hF := binaryCommonHeadValue_norm_swap_le hK (by omega) hab hm hrows hlong hβ
    rw [max_eq_left hF]
    have hTab : (⟨rows' 0,(binaryPartitionSet_mem_iff.mp
        (Fintype.mem_piFinset.mp hrows' (0 : Fin (K+1)))).2⟩ : {ρ : Fin (K+1) → ℕ // Antitone ρ}) = ⟨σ,hσ'⟩ :=
      Subtype.ext hσe
    have hTab' := congrArg binaryStandardCount hTab
    change ‖binaryCommonHeadValue a b m rows β 0‖/‖binaryCommonHeadValue a b m' rows' β 0‖ ≤
      (C*((K+1 : ℕ) : ℝ)/M)^(i+j)*((binaryStandardCount ⟨rows 0,hρ⟩ : ℝ)/
        (binaryStandardCount ⟨rows' 0,(binaryPartitionSet_mem_iff.mp
          (Fintype.mem_piFinset.mp hrows' (0 : Fin (K+1)))).2⟩ : ℝ)) at hRat
    rw [hTab'] at hRat
    exact (div_le_iff₀ hQ'pos).mp hRat

end Foulkes.FixedScale
