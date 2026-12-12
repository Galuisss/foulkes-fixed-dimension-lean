import Foulkes.FixedScale.BinaryQuantumHookCorrection
import Foulkes.FixedScale.BinaryTableauHook
import Foulkes.TauCeti.Combinatorics.Young.HookLength.Erase

open scoped BigOperators

namespace Foulkes.FixedScale

noncomputable def binaryDiagramHookCorrection (β : ℝ) (μ : _root_.YoungDiagram) : ℝ :=
  ∑ c ∈ μ.cells, binaryQuantumHookCorrection β (μ.hookLength c)

noncomputable def binaryDiagramQuantumHookProduct (β : ℝ) (μ : _root_.YoungDiagram) : ℝ :=
  ∏ c ∈ μ.cells, binaryQuantum β (μ.hookLength c)

/-- The quantum hook product factors into the integer hook product
and the exponential of the full regularized logarithmic correction. -/
theorem binaryDiagramQuantumHookProduct_eq {β : ℝ} (hβ : 0 ≤ β) (μ : _root_.YoungDiagram) :
    binaryDiagramQuantumHookProduct β μ =
      (∏ c ∈ μ.cells, (μ.hookLength c : ℝ))*Real.exp (binaryDiagramHookCorrection β μ) := by
  unfold binaryDiagramQuantumHookProduct binaryDiagramHookCorrection
  rw [Real.exp_sum,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun c _ ↦ binaryQuantum_eq_mul_exp_hookCorrection hβ
    (by exact_mod_cast _root_.YoungDiagram.hookLength_pos μ c))

/-- Removing one corner changes the logarithmic correction by at most
order β² times the square of the diagram size. -/
theorem binaryDiagramHookCorrection_sub_erase_le :
    ∃ A : ℝ, 0 < A ∧ ∀ {β : ℝ} {μ : _root_.YoungDiagram} {c : ℕ × ℕ},
      0 ≤ β → β*(μ.card : ℝ) ≤ 2 → μ.IsCorner c →
      |binaryDiagramHookCorrection β μ-binaryDiagramHookCorrection β (μ.erase c)| ≤
        A*(μ.card : ℝ)^2*β^2 := by
  obtain ⟨A,hA,hCorr⟩ := binaryQuantumHookCorrection_sub_le
  refine ⟨A,hA,?_⟩
  intro β μ c hβ hβK hc
  let N : ℝ := μ.card
  let C := A*N*β^2
  let ν := μ.erase c
  let f (d : ℕ × ℕ) := binaryQuantumHookCorrection β (μ.hookLength d)
  let g (d : ℕ × ℕ) := binaryQuantumHookCorrection β (ν.hookLength d)
  have hff : μ.hookLength c = 1 := (_root_.YoungDiagram.isCorner_iff_hookLength_eq_one.mp hc).2
  have hG : 1 ≤ N := by
    dsimp [N]
    exact_mod_cast (show 1 ≤ μ.card from hc.card_pos)
  have hs : |f c| ≤ C := by
    have h := hCorr hβ (show (0 : ℝ) ≤ 0 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
      hG hβK
    simpa only [binaryQuantumHookCorrection_zero_arg,sub_zero,mul_one,f,hff,Nat.cast_one,C] using h
  have hd (d : ℕ × ℕ) (hd : d ∈ ν.cells) : |f d-g d| ≤ C := by
    have he := hc.hookLength_erase hd
    have hU : ν.hookLength d ≤ μ.hookLength d := by rw [he]; split_ifs <;> omega
    have hsub : μ.hookLength d ≤ ν.hookLength d+1 := by rw [he]; split_ifs <;> omega
    have hV : (μ.hookLength d : ℝ) ≤ N := by
      dsimp [N]
      exact_mod_cast μ.hookLength_le_card (_root_.YoungDiagram.mem_of_mem_erase hd)
    have hQ := hCorr hβ (show (0 : ℝ) ≤ ν.hookLength d by positivity)
      (show (ν.hookLength d : ℝ) ≤ μ.hookLength d by exact_mod_cast hU) hV hβK
    have hsub' : (μ.hookLength d : ℝ)-(ν.hookLength d : ℝ) ≤ 1 := by
      have hsub'' : (μ.hookLength d : ℝ) ≤ (ν.hookLength d : ℝ)+1 := by exact_mod_cast hsub
      linarith only [hsub'']
    exact hQ.trans ((mul_le_mul_of_nonneg_left hsub' (by positivity)).trans_eq (mul_one C))
  have hdecomp : binaryDiagramHookCorrection β μ-binaryDiagramHookCorrection β ν =
      (∑ d ∈ ν.cells, (f d-g d))+f c := by
    unfold binaryDiagramHookCorrection
    change (∑ d ∈ μ.cells, f d)-(∑ d ∈ ν.cells, g d) = _
    rw [← Finset.sum_erase_add _ _ ((_root_.YoungDiagram.mem_cells c).mpr hc.mem),← hc.cells_erase,
      Finset.sum_sub_distrib]
    ring
  have hcard : (ν.card : ℝ)+1 = N := by
    dsimp [ν,N]
    exact_mod_cast hc.card_erase
  calc
    _ = |(∑ d ∈ ν.cells, (f d-g d))+f c| := by rw [hdecomp]
    _ ≤ (∑ d ∈ ν.cells, |f d-g d|)+|f c| :=
      (abs_add_le ..).trans (add_le_add (Finset.abs_sum_le_sum_abs ..) le_rfl)
    _ ≤ (∑ _ ∈ ν.cells, C)+C := add_le_add (Finset.sum_le_sum hd) hs
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,show ν.cells.card=ν.card from rfl,← add_one_mul,hcard]
      dsimp [C,N]
      ring

/-- The real quantum-hook cost of restoring a corner differs from
its exact integer-hook cost by a controlled exponential factor. -/
theorem binaryDiagramQuantumHookProduct_ratio_le :
    ∃ A : ℝ, 0 < A ∧ ∀ {β : ℝ} {μ : _root_.YoungDiagram} {c : ℕ × ℕ},
      0 ≤ β → β*(μ.card : ℝ) ≤ 2 → μ.IsCorner c →
      binaryDiagramQuantumHookProduct β μ / binaryDiagramQuantumHookProduct β (μ.erase c) ≤
        Real.exp (A*(μ.card : ℝ)^2*β^2)*
          ((∏ d ∈ μ.cells, (μ.hookLength d : ℝ))/∏ d ∈ (μ.erase c).cells, ((μ.erase c).hookLength d : ℝ)) := by
  obtain ⟨A,hA,h⟩ := binaryDiagramHookCorrection_sub_erase_le
  refine ⟨A,hA,?_⟩
  intro β μ c hβ hsmall hc
  rw [binaryDiagramQuantumHookProduct_eq hβ,binaryDiagramQuantumHookProduct_eq hβ,mul_div_mul_comm,
    ← Real.exp_sub,mul_comm]
  apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans (h hβ hsmall hc)))
  positivity

end Foulkes.FixedScale
