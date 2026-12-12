import Foulkes.FixedScale.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Multinomial

namespace Foulkes.FixedScale

/-- Counting positive-color factors and their degrees gives the separation
between the first group and every higher group in a long term. -/
theorem binary_long_group_separation {ι : Type*} (s : Finset ι)
    {v n : ι → ℕ} {K p l n₁ : ℕ}
    (hv : ∀ i ∈ s, 2 ≤ v i)
    (hl : l = n₁ + ∑ i ∈ s, n i)
    (hK : K = p + n₁ + ∑ i ∈ s, v i * n i)
    (hlong : 9 * K ≤ 10 * l) :
    4 * K ≤ 5 * n₁ ∧ ∀ i ∈ s, 0 < n i → 5 * (v i + n i - 2) ≤ K := by
  let E := ∑ i ∈ s, (v i - 1) * n i
  have hsum : (∑ i ∈ s, v i * n i) = (∑ i ∈ s, n i) + E := by
    unfold E
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have he : v i = 1 + (v i - 1) := by have := hv i hi; omega
    conv_lhs => rw [he]
    rw [Nat.add_mul, one_mul]
  have hnon : (∑ i ∈ s, n i) ≤ E := Finset.sum_le_sum fun i hi ↦ by
    have h : 1 ≤ v i - 1 := by have := hv i hi; omega
    simpa only [one_mul] using Nat.mul_le_mul_right (n i) h
  have he : K = p + l + E := by omega
  refine ⟨by omega, ?_⟩
  intro i hi hni
  have hv₁ : 1 ≤ v i - 1 := by have := hv i hi; omega
  have hup : (v i - 1) * n i ≤ E :=
    Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((v j - 1) * n j)) hi
  have hvi : v i - 1 ≤ E := by
    exact (Nat.le_mul_of_pos_right _ hni).trans hup
  have hni' : n i ≤ E := by
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < v i - 1)).trans hup
  omega

/-- The row-major index is at least the row number. In a noncolumn
partition, a cell after the first column has a strict shift inequality. -/
theorem binary_first_group_match (row col : ℕ) {width : ℕ → ℕ}
    (hw : ∀ i < row, 1 ≤ width i) :
    let slot := (∑ i ∈ Finset.range row, width i) + col
    (row : ℤ) - col ≤ slot ∧ (0 < col → (row : ℤ) - col < slot) := by
  have hs : row ≤ ∑ i ∈ Finset.range row, width i := by
    calc
      row = ∑ _i ∈ Finset.range row, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi ↦ hw i (Finset.mem_range.mp hi)
  dsimp
  omega

theorem binary_higher_group_match {K n₁ slot v n : ℕ} {cell : ℤ}
    (hK : 0 < K) (hn₁ : 4 * K ≤ 5 * n₁) (hslot : n₁ ≤ slot)
    (hu : 5 * (v + n - 2) ≤ K) (hcell : cell ≤ ((v + n - 2 : ℕ) : ℤ)) :
    cell < slot := by omega

noncomputable def binaryDisplacement (l : ℕ) (totalCellShift : ℝ) : ℝ :=
  (∑ t ∈ Finset.range l, (t : ℝ)) - totalCellShift

/-- When a degree-one shape is extended, its new cell can only increase
the matched displacement. -/
theorem binaryDisplacement_add_cell {l n₁ : ℕ} {S content : ℝ}
    (hn : n₁ ≤ l) (hc : -(n₁ : ℝ) ≤ content) :
    binaryDisplacement l S ≤ binaryDisplacement (l + 1) (S - content) := by
  have hn' : (n₁ : ℝ) ≤ l := by exact_mod_cast hn
  simp only [binaryDisplacement, Finset.sum_range_succ]
  linarith


/-- A multinomial choice of part sizes is bounded by 2 to the power of
the total weighted size. The geometric weights give the composition count. -/
theorem binary_weighted_multinomial_le {d : ℕ} (n : Fin d → ℕ) :
    (Nat.multinomial Finset.univ n : ℝ) ≤
      (2 : ℝ)^(∑ i : Fin d, (i.val + 1) * n i) := by
  classical
  let w (i : Fin d) : ℝ := (1 / 2 : ℝ)^(i.val + 1)
  let K := ∑ i : Fin d, (i.val + 1) * n i
  have hw₀ (i : Fin d) : 0 ≤ w i := by dsimp [w]; positivity
  have hw : (∑ i : Fin d, w i) ≤ 1 := by
    have hg := summable_geometric_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have hs : Summable (fun j : ℕ ↦ (1 / 2 : ℝ)^(j + 1)) := by
      simpa only [pow_succ'] using hg.mul_left (1 / 2 : ℝ)
    change (∑ i : Fin d, (1 / 2 : ℝ)^(i.val + 1)) ≤ 1
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (1 / 2 : ℝ)^(j + 1))]
    refine (hs.sum_le_tsum (Finset.range d) (fun j _ ↦ by positivity)).trans_eq ?_
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hmem : n ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) (∑ i : Fin d, n i) := by
    simp [Finset.mem_piAntidiag]
  have hterm :
      (Nat.multinomial Finset.univ n : ℝ) * (∏ i : Fin d, w i ^ n i) ≤
        (∑ i : Fin d, w i) ^ (∑ i : Fin d, n i) := by
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    exact Finset.single_le_sum (f := fun k : Fin d → ℕ ↦
      (Nat.multinomial Finset.univ k : ℝ) * ∏ i : Fin d, w i ^ k i)
      (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hw₀ i) _)) hmem
  have he : (∏ i : Fin d, w i ^ n i) = (1 / 2 : ℝ)^K := by
    dsimp [w, K]
    simp_rw [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum]
  rw [he] at hterm
  have hterm' := hterm.trans
    (pow_le_one₀ (Finset.sum_nonneg fun i _ ↦ hw₀ i) hw)
  have hp : 0 < (2 : ℝ)^K := by positivity
  change _ ≤ (2 : ℝ)^K
  rw [one_div, inv_pow] at hterm'
  exact (le_of_mul_le_mul_right
    (show (Nat.multinomial Finset.univ n : ℝ) * ((2 : ℝ)^K)⁻¹ ≤
      (2 : ℝ)^K * ((2 : ℝ)^K)⁻¹ by simpa [hp.ne'] using hterm') (inv_pos.mpr hp))

end Foulkes.FixedScale
