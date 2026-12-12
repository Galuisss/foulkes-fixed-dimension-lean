import Foulkes.FixedScale.GapReduction

namespace Foulkes.FixedScale

open Configuration

private theorem exists_rounded_gaps {n width : ℕ} (rows : Fin n → ℕ)
    (keep : ℕ → Prop) {lo : ℕ → ℕ} (hw : 0 < width)
    (hlo : ∀ j, ¬keep j → lo j ≤ rowGap rows j) :
    ∃ g cut : ℕ → ℕ, ∀ j,
      rowGap rows j = g j + width * cut j ∧
      (keep j → g j = rowGap rows j) ∧
      (¬keep j → lo j ≤ g j ∧ g j < lo j + width) := by
  classical
  have h (j : ℕ) : ∃ v cut : ℕ,
      rowGap rows j = v + width * cut ∧
      (keep j → v = rowGap rows j) ∧ (¬keep j → lo j ≤ v ∧ v < lo j + width) := by
    by_cases hj : keep j
    · exact ⟨rowGap rows j, 0, by simp, fun _ ↦ rfl, fun he ↦ (he hj).elim⟩
    · obtain ⟨v, k, h₁, h₂, h₃⟩ := exists_reduced_gap (hlo j hj) hw
      exact ⟨v, k, h₃, fun he ↦ (hj he).elim, fun _ ↦ ⟨h₁, h₂⟩⟩
  choose g cut hg using h
  exact ⟨g, cut, hg⟩

private theorem size_rowsFromGaps_le {n B : ℕ} {g : ℕ → ℕ} (hg : ∀ j < n, g j ≤ B) :
    (∑ i : Fin n, rowsFromGaps n g i) ≤ n * n * B := by
  calc
    _ ≤ ∑ _i : Fin n, n * B := by
      apply Finset.sum_le_sum
      intro i _
      unfold rowsFromGaps
      calc
        _ ≤ ∑ _j ∈ Finset.Ico i.val n, B :=
          Finset.sum_le_sum fun j hj ↦ hg j (Finset.mem_Ico.mp hj).2
        _ ≤ _ := by
          simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
          exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = _ := by simp [mul_assoc]

private theorem Configuration.snd_row_le_size {r : ℕ} (x : Configuration r) :
    2 * x.rows (Fin.succ (0 : Fin (r + 2))) ≤ x.a * x.b := by
  exact_mod_cast x.two_m_le

private theorem Configuration.degree_bounds_of_row {r : ℕ} {x y : Configuration r}
    {m C : ℕ} (ha : y.a = x.a) (hm : m * x.a^2 ≤ y.rows (Fin.succ (0 : Fin (r + 2))))
    (hsize : ∑ i, y.rows i ≤ C * x.a^2) :
    (2 * m) * x.a ≤ y.b ∧ y.b ≤ C * x.a := by
  have hpos : 0 < x.a := by have := x.a_ge_two; omega
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hpos
    calc
      _ = 2 * (m * x.a^2) := by ring
      _ ≤ 2 * y.rows (Fin.succ (0 : Fin (r + 2))) := Nat.mul_le_mul_left _ hm
      _ ≤ x.a * y.b := by rw [← ha]; exact y.snd_row_le_size
  · apply Nat.le_of_mul_le_mul_left _ hpos
    calc
      _ = ∑ i, y.rows i := by rw [y.size, ha]
      _ ≤ C * x.a^2 := hsize
      _ = _ := by ring

/-- Retain the tail below the second row, and retain a second gap between
3a² and 3a² plus one rectangle width. -/
theorem exists_middle_gap_reduction {r : ℕ} (x : Configuration r) {c C : ℕ}
    (hc : 0 < c) (hk : x.rows (Fin.succ (Fin.succ (0 : Fin (r + 1)))) ≤ C * x.a^2)
    (hgap : 3 * x.a^2 ≤ rowGap x.rows 1) :
    ∃ y : Configuration r, y.a = x.a ∧ 6 * x.a ≤ y.b ∧
      y.b ≤ ((r + 3)^2 * max C (3 + c)) * x.a ∧
      (∀ i : Fin (r + 1), y.rows i.succ.succ = x.rows i.succ.succ) ∧
      3 * x.a^2 ≤ y.rows (Fin.succ (0 : Fin (r + 2))) ∧
      ∃ cuts : ℕ → ℕ, ∀ i, x.rows i = y.rows i + (c * x.a) * rowsFromGaps (r + 3) cuts i := by
  let width := c * x.a
  let lo (j : ℕ) := if j = 1 then 3 * x.a^2 else 0
  have ha : 0 < x.a := by have := x.a_ge_two; omega
  have hwidth₀ : 0 < width := Nat.mul_pos hc ha
  have hwidth : width ≤ c * x.a^2 := by
    have ha₁ : 1 ≤ x.a := by omega
    calc
      _ = c * (x.a * 1) := by simp [width]
      _ ≤ _ := Nat.mul_le_mul_left _ (by simpa [pow_two] using Nat.mul_le_mul_left x.a ha₁)
  obtain ⟨g, cuts, hg⟩ := exists_rounded_gaps x.rows (fun j ↦ 2 ≤ j) hwidth₀
    (lo := lo) (fun j _ ↦ by
      by_cases h : j = 1
      · simpa [lo, h] using hgap
      · simp [lo, h])
  have hgl : 3 * x.a^2 ≤ g 1 := by
    simpa [lo] using ((hg 1).2.2 (by decide)).1
  have hgm : 3 * x.a^2 ≤ rowsFromGaps (r + 3) g (Fin.succ (0 : Fin (r + 2))) :=
    le_rowsFromGaps_of_le_gap (by simp) (by omega) hgl
  have hsize : x.a * x.a ≤ ∑ i, rowsFromGaps (r + 3) g i := by
    have hs := Finset.single_le_sum
      (f := rowsFromGaps (r + 3) g) (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ (1 : Fin (r + 3)))
    exact (show x.a * x.a ≤ 3 * x.a^2 by simp [pow_two]; omega).trans (hgm.trans hs)
  obtain ⟨y, hay, hy, hcuts⟩ := x.exists_configuration_from_reduced_gaps
    (fun j _ ↦ (hg j).1) (show x.a ∣ width by exact dvd_mul_left _ _) hsize
  have hgy : ∀ j < r + 3, g j ≤ max C (3 + c) * x.a^2 := by
    intro j _
    by_cases h : 2 ≤ j
    · rw [(hg j).2.1 h]
      have hrow := paddedRow_antitone x.sorted (show 2 ≤ j from h)
      have hp : paddedRow x.rows 2 = x.rows (Fin.succ (Fin.succ (0 : Fin (r + 1)))) := by
        rw [paddedRow, dite_eq_left (show 2 < r + 3 by omega)]
        congr 1
      rw [hp] at hrow
      exact (Nat.sub_le _ _).trans (hrow.trans (hk.trans (Nat.mul_le_mul_right _ (le_max_left _ _))))
    · have hu := ((hg j).2.2 h).2.le
      have hl : lo j ≤ 3 * x.a^2 := by dsimp [lo]; split <;> simp
      exact hu.trans ((Nat.add_le_add hl hwidth).trans (by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (le_max_right _ _)))
  have hsize_y : ∑ i, y.rows i ≤ ((r + 3)^2 * max C (3 + c)) * x.a^2 := by
    rw [hy]
    simpa only [pow_two, mul_assoc] using size_rowsFromGaps_le hgy
  have hmy : 3 * x.a^2 ≤ y.rows (Fin.succ (0 : Fin (r + 2))) := by simpa [hy] using hgm
  obtain ⟨hby₁, hby₂⟩ := Configuration.degree_bounds_of_row hay hmy hsize_y
  refine ⟨y, hay, hby₁, hby₂, ?_, hmy, cuts, hcuts⟩
  intro i
  rw [hy, ← rowsFromGaps_rowGap x.sorted]
  unfold rowsFromGaps
  apply Finset.sum_congr rfl
  intro j hj
  exact (hg j).2.1 ((show 2 ≤ i.succ.succ.val by simp).trans (Finset.mem_Ico.mp hj).1)

/-- Retain one large gap below the second row and reduce all other gaps
below a single rectangle width. -/
theorem exists_large_gap_reduction {r : ℕ} (x : Configuration r) {c j : ℕ}
    (hc : 0 < c) (hj₀ : 2 ≤ j) (hj₁ : j < r + 3)
    (hgap : 2 * (r + 3) * x.a^2 ≤ rowGap x.rows j) :
    ∃ y : Configuration r, y.a = x.a ∧ 4 * (r + 3) * x.a ≤ y.b ∧
      y.b ≤ ((r + 3)^2 * (2 * (r + 3) + c)) * x.a ∧
      (∀ i : Fin (r + 3), i.val ≤ j → y.a^2 ≤ y.rows i) ∧
      ∃ cuts : ℕ → ℕ, ∀ i, x.rows i = y.rows i + (c * x.a) * rowsFromGaps (r + 3) cuts i := by
  let width := c * x.a
  let lo (i : ℕ) := if i = j then 2 * (r + 3) * x.a^2 else 0
  have ha : 0 < x.a := by have := x.a_ge_two; omega
  have hwidth₀ : 0 < width := Nat.mul_pos hc ha
  have hwidth : width ≤ c * x.a^2 := by
    have ha₁ : 1 ≤ x.a := by omega
    calc
      _ = c * (x.a * 1) := by simp [width]
      _ ≤ _ := Nat.mul_le_mul_left _ (by simpa [pow_two] using Nat.mul_le_mul_left x.a ha₁)
  obtain ⟨g, cuts, hg⟩ := exists_rounded_gaps x.rows (fun _ ↦ False) hwidth₀
    (lo := lo) (fun i _ ↦ by
      by_cases h : i = j
      · simpa [lo, h] using hgap
      · simp [lo, h])
  have hgj : 2 * (r + 3) * x.a^2 ≤ g j := by simpa [lo] using ((hg j).2.2 (by simp)).1
  have hprefix (i : Fin (r + 3)) (hi : i.val ≤ j) :
      2 * (r + 3) * x.a^2 ≤ rowsFromGaps (r + 3) g i :=
    le_rowsFromGaps_of_le_gap hi hj₁ hgj
  have hsrow : x.a^2 ≤ 2 * (r + 3) * x.a^2 := by
    simpa using Nat.mul_le_mul_right (x.a^2) (show 1 ≤ 2 * (r + 3) by omega)
  have hsize : x.a * x.a ≤ ∑ i, rowsFromGaps (r + 3) g i := by
    rw [← pow_two]
    exact hsrow.trans ((hprefix (1 : Fin (r + 3)) (by change 1 ≤ j; omega)).trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (1 : Fin (r + 3)))))
  obtain ⟨y, hay, hy, hcuts⟩ := x.exists_configuration_from_reduced_gaps
    (fun i _ ↦ (hg i).1) (show x.a ∣ width by exact dvd_mul_left _ _) hsize
  have hgy : ∀ i < r + 3, g i ≤ (2 * (r + 3) + c) * x.a^2 := by
    intro i _
    have hl : lo i ≤ 2 * (r + 3) * x.a^2 := by dsimp [lo]; split <;> simp
    exact ((hg i).2.2 (by simp)).2.le.trans
      ((Nat.add_le_add hl hwidth).trans_eq (Nat.add_mul _ _ _).symm)
  have hsize_y : ∑ i, y.rows i ≤ ((r + 3)^2 * (2 * (r + 3) + c)) * x.a^2 := by
    rw [hy]
    simpa only [pow_two, mul_assoc] using size_rowsFromGaps_le hgy
  have hmy : 2 * (r + 3) * x.a^2 ≤ y.rows (Fin.succ (0 : Fin (r + 2))) := by
    rw [hy]
    exact hprefix _ (by change 1 ≤ j; omega)
  obtain ⟨hby₁, hby₂⟩ := Configuration.degree_bounds_of_row hay hmy hsize_y
  refine ⟨y, hay, (by simpa only [← mul_assoc, show 2 * 2 = 4 by decide] using hby₁), hby₂, ?_, cuts, hcuts⟩
  intro i hi
  rw [hay, hy]
  exact hsrow.trans (hprefix i hi)

end Foulkes.FixedScale
