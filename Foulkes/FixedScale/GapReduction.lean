import Foulkes.FixedScale.Scales
import Mathlib.Algebra.BigOperators.Intervals

namespace Foulkes.FixedScale

/-- Reduce a gap by a multiple of the rectangle width, with a prescribed
lower endpoint for the retained gap. -/
theorem exists_reduced_gap {g lo width : ℕ} (hlo : lo ≤ g) (hw : 0 < width) :
    ∃ g' k : ℕ, lo ≤ g' ∧ g' < lo + width ∧ g = g' + width * k := by
  refine ⟨lo + (g - lo) % width, (g - lo) / width, by omega, ?_, ?_⟩
  · have h := Nat.mod_lt (g - lo) hw
    omega
  · have h := Nat.mod_add_div (g - lo) width
    omega

def paddedRow {n : ℕ} (rows : Fin n → ℕ) (i : ℕ) : ℕ :=
  if hi : i < n then rows ⟨i, hi⟩ else 0

theorem paddedRow_antitone {n : ℕ} {rows : Fin n → ℕ} (hrows : Antitone rows) :
    Antitone (paddedRow rows) := by
  intro i j hij
  by_cases hj : j < n
  · simp only [paddedRow, dite_eq_left hj, dite_eq_left (hij.trans_lt hj)]
    exact hrows (show (⟨i, hij.trans_lt hj⟩ : Fin n) ≤ ⟨j, hj⟩ from hij)
  · simp [paddedRow, hj]

def rowGap {n : ℕ} (rows : Fin n → ℕ) (i : ℕ) : ℕ :=
  paddedRow rows i - paddedRow rows (i + 1)

def rowsFromGaps (n : ℕ) (g : ℕ → ℕ) (i : Fin n) : ℕ :=
  ∑ j ∈ Finset.Ico i.val n, g j

theorem rowsFromGaps_antitone (n : ℕ) (g : ℕ → ℕ) : Antitone (rowsFromGaps n g) := by
  intro i j hij
  unfold rowsFromGaps
  exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left hij)

theorem le_rowsFromGaps_of_le_gap {n : ℕ} {g : ℕ → ℕ} {i : Fin n} {j M : ℕ}
    (hij : i.val ≤ j) (hj : j < n) (hM : M ≤ g j) : M ≤ rowsFromGaps n g i :=
  hM.trans (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (g k)) (Finset.mem_Ico.mpr ⟨hij, hj⟩))

theorem paddedRow_eq_sum_gaps {n : ℕ} {rows : Fin n → ℕ} (hrows : Antitone rows)
    {i : ℕ} (hi : i ≤ n) :
    paddedRow rows i = ∑ j ∈ Finset.Ico i n, rowGap rows j := by
  suffices h : ∀ d i : ℕ, i + d = n →
      paddedRow rows i = ∑ j ∈ Finset.Ico i n, rowGap rows j from h (n - i) i (by omega)
  intro d
  induction d with
  | zero =>
    intro i hi
    simp [paddedRow, show i = n by omega]
  | succ d ih =>
    intro i hi
    have hin : i < n := by omega
    have hs := ih (i + 1) (by omega)
    rw [Finset.sum_eq_sum_Ico_succ_bot hin, ← hs, rowGap]
    have hmono : paddedRow rows (i + 1) ≤ paddedRow rows i :=
      paddedRow_antitone hrows (Nat.le_succ i)
    omega

theorem rowsFromGaps_rowGap {n : ℕ} {rows : Fin n → ℕ} (hrows : Antitone rows) :
    rowsFromGaps n (rowGap rows) = rows := by
  funext i
  rw [rowsFromGaps, ← paddedRow_eq_sum_gaps hrows i.isLt.le]
  simp [paddedRow, i.isLt]

/-- A sum of removed rectangles describes the rowwise loss. Its total size
is divisible by the rectangle width. -/
theorem rows_eq_reduced_add_rectangles {n width : ℕ} {rows : Fin n → ℕ}
    (hrows : Antitone rows) {g k : ℕ → ℕ}
    (hgap : ∀ j < n, rowGap rows j = g j + width * k j) :
    ∀ i, rows i = rowsFromGaps n g i + width * rowsFromGaps n k i := by
  intro i
  conv_lhs => rw [← rowsFromGaps_rowGap hrows]
  unfold rowsFromGaps
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j hj ↦ hgap j (Finset.mem_Ico.mp hj).2

theorem dvd_size_reduced {n width a : ℕ} {rows : Fin n → ℕ}
    (hrows : Antitone rows) {g k : ℕ → ℕ}
    (hgap : ∀ j < n, rowGap rows j = g j + width * k j)
    (hwidth : a ∣ width) (hsize : a ∣ ∑ i, rows i) :
    a ∣ ∑ i, rowsFromGaps n g i := by
  have hs : (∑ i, rows i) = (∑ i, rowsFromGaps n g i) + width * ∑ i, rowsFromGaps n k i := by
    simp_rw [rows_eq_reduced_add_rectangles hrows hgap, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hd : a ∣ width * ∑ i, rowsFromGaps n k i := dvd_mul_of_dvd_left hwidth _
  have hd' := Nat.dvd_sub hsize hd
  rwa [hs, Nat.add_sub_cancel] at hd'

namespace Configuration

/-- When the degree ratio is large and the second row is at most of order
a², shorten only the first row to reach a prescribed total C a². -/
theorem exists_first_row_reduction {r : ℕ} (x : Configuration r) {C : ℕ}
    (hC : 1 ≤ C) (hdegree : C * x.a ≤ x.b)
    (htail : x.rows (Fin.succ (0 : Fin (r + 2))) +
      (∑ i : Fin (r + 2), x.rows i.succ) ≤ C * x.a^2) :
    ∃ y : Configuration r, y.a = x.a ∧ y.b = C * x.a ∧
      y.rows 0 ≤ x.rows 0 ∧ (∀ i : Fin (r + 2), y.rows i.succ = x.rows i.succ) ∧ y.box = x.box := by
  let S := ∑ i : Fin (r + 2), x.rows i.succ
  let h := C * x.a^2 - S
  have htail' : x.rows (Fin.succ (0 : Fin (r + 2))) + S ≤ C * x.a^2 := htail
  have hs : x.rows 0 + S = x.a * x.b := by
    have hs := x.size
    rw [Fin.sum_univ_succ] at hs
    exact hs
  have hsum : S ≤ C * x.a^2 := by omega
  change x.rows 1 + S ≤ C * x.a^2 at htail'
  have hh : x.rows 1 ≤ h := by dsimp [h]; omega
  have htotal : C * x.a^2 ≤ x.a * x.b := by
    calc
      _ = x.a * (C * x.a) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hdegree
  let y : Configuration r :=
    { a := x.a
      b := C * x.a
      rows := Fin.cons h (fun i : Fin (r + 2) ↦ x.rows i.succ)
      a_ge_two := x.a_ge_two
      a_le_b := by
        simpa using Nat.mul_le_mul_right x.a hC
      sorted := by
        intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact le_rfl
          | succ j =>
            change x.rows j.succ ≤ h
            exact (x.sorted (Fin.succ_le_succ_iff.2 (Fin.zero_le j))).trans hh
        | succ i =>
          cases j using Fin.cases with
          | zero => exact False.elim (by simp at hij)
          | succ j => exact x.sorted hij
      size := by
        rw [Fin.sum_univ_succ]
        change h + S = x.a * (C * x.a)
        rw [← show C * x.a^2 = x.a * (C * x.a) by ring]
        dsimp [h]
        omega }
  refine ⟨y, rfl, rfl, ?_, fun _ ↦ rfl, rfl⟩
  change h ≤ x.rows 0
  dsimp [h]
  omega


theorem row_le_size {r : ℕ} (x : Configuration r) (i : Fin (r + 3)) :
    x.rows i ≤ x.a * x.b := by
  rw [← x.size]
  exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (x.rows j)) (Finset.mem_univ i)

theorem box_div_le_of_square_degree {r : ℕ} (x : Configuration r)
    (hb : x.b ≤ x.a^2) :
    x.box / x.a ≤ (2 : ℝ)^(r + 2) * (x.a : ℝ)^(2 * r + 3) := by
  have ha : (1 : ℝ) ≤ x.a := by
    exact_mod_cast (show 1 ≤ x.a by have := x.a_ge_two; omega)
  have ha₂ : 1 ≤ (x.a : ℝ)^2 := one_le_pow₀ ha
  have hp : x.box ≤ (2 * (x.a : ℝ)^2)^(r + 2) := by
    unfold box
    have hbound (i : Fin (r + 2)) :
        (x.rows i.succ : ℝ) / x.a ≤ (x.a : ℝ)^2 := by
      have hrow : (x.rows i.succ : ℝ) ≤ (x.a : ℝ) * x.b := by exact_mod_cast x.row_le_size i.succ
      have hb' : (x.b : ℝ) ≤ (x.a : ℝ)^2 := by exact_mod_cast hb
      exact ((div_le_iff₀ x.a_pos).2 (by linarith)).trans hb'
    calc
      _ ≤ ∏ _ : Fin (r + 2), (2 * (x.a : ℝ)^2) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by linarith [hbound i]
      _ = _ := by simp
  refine (div_le_div_of_nonneg_right hp x.a_pos.le).trans_eq ?_
  rw [mul_pow, ← pow_mul, show 2 * (r + 2) = (2 * r + 3) + 1 by omega, pow_succ]
  field_simp
  ring

/-- Keeping the rows below the second preserves their box factors. A long
retained second row then bounds the original box ratio by a quadratic
function of the retained box ratio. -/
theorem box_div_le_sq_of_preserved_tail {r : ℕ} (x y : Configuration r) {γ : ℝ}
    (hγ : 0 < γ) (ha : y.a = x.a)
    (hrows : ∀ i : Fin (r + 1), y.rows i.succ.succ = x.rows i.succ.succ)
    (hk : γ * x.b ≤ x.k) (hm : (x.a : ℝ)^2 ≤ y.m) :
    x.box / x.a ≤ (2 / γ) * (y.box / y.a)^2 := by
  let T := ∏ i : Fin (r + 1), (1 + (x.rows i.succ.succ : ℝ) / x.a)
  have hT₀ : 0 ≤ T := Finset.prod_nonneg fun _ _ ↦ by positivity
  have hboxX : x.box = (1 + x.m / x.a) * T := x.box_split
  have hboxY : y.box = (1 + y.m / x.a) * T := by
    rw [y.box_split, ha]
    simp_rw [hrows]
    rfl
  have hm' : (x.a : ℝ) ≤ y.m / x.a :=
    (le_div_iff₀ x.a_pos).2 (by simpa [pow_two] using hm)
  have hTy : T ≤ y.box / x.a := by
    rw [hboxY]
    calc
      T ≤ ((1 + y.m / x.a) / x.a) * T :=
        le_mul_of_one_le_left hT₀ ((le_div_iff₀ x.a_pos).2 (by linarith))
      _ = _ := by ring
  have hkT : x.k / x.a ≤ T := by
    unfold T
    rw [Fin.prod_univ_succ]
    have hrest : 1 ≤ ∏ i : Fin r, (1 + (x.rows i.succ.succ.succ : ℝ) / x.a) :=
      Finset.one_le_prod₀ fun i _ ↦ le_add_of_nonneg_right (by positivity)
    exact (le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1)).trans
      (le_mul_of_one_le_right (by positivity) hrest)
  have hb₁ : (1 : ℝ) ≤ x.b := by
    exact_mod_cast (show 1 ≤ x.b by have := x.a_ge_two; have := x.a_le_b; omega)
  have hxb : (1 + x.m / x.a) / x.a ≤ 2 * ((x.b : ℝ) / x.a) := by
    rw [← mul_div_assoc]
    have hm₀ : x.m ≤ (x.b : ℝ) * x.a := by
      rw [mul_comm]
      exact_mod_cast x.row_le_size (Fin.succ (0 : Fin (r + 2)))
    have hm₁ : x.m / x.a ≤ x.b := (div_le_iff₀ x.a_pos).2 hm₀
    exact div_le_div_of_nonneg_right (by linarith) x.a_pos.le
  have hby : (x.b : ℝ) / x.a ≤ (y.box / x.a) / γ := by
    apply (le_div_iff₀ hγ).2
    rw [mul_comm, ← mul_div_assoc]
    exact (div_le_div_of_nonneg_right hk x.a_pos.le).trans (hkT.trans hTy)
  rw [ha, hboxX]
  calc
    _ = ((1 + x.m / x.a) / x.a) * T := by ring
    _ ≤ (2 * ((x.b : ℝ) / x.a)) * T := mul_le_mul_of_nonneg_right hxb hT₀
    _ ≤ (2 * ((x.b : ℝ) / x.a)) * (y.box / x.a) :=
      mul_le_mul_of_nonneg_left hTy (by positivity)
    _ ≤ (2 * ((y.box / x.a) / γ)) * (y.box / x.a) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hby (by norm_num)) (hT₀.trans hTy)
    _ = _ := by ring


private theorem card_fin_filter_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).card = k := by
  refine Eq.trans ?_ (Finset.card_range k)
  refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact ⟨⟨j, hj'.trans_le hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩

/-- A prefix of h rows of size at least a² forces the retained box ratio
to be at least a^(h-2). -/
theorem box_div_ge_of_long_prefix {r : ℕ} (x : Configuration r) {h : ℕ}
    (hh : 3 ≤ h) (hr : h ≤ r + 3)
    (hrows : ∀ i : Fin (r + 3), i.val < h → x.a^2 ≤ x.rows i) :
    (x.a : ℝ)^(h - 2) ≤ x.box / x.a := by
  let S := Finset.univ.filter (fun i : Fin (r + 2) ↦ i.val < h - 1)
  have hcard : S.card = h - 1 := card_fin_filter_lt (by omega)
  have hp : (x.a : ℝ)^(h - 1) ≤ x.box := by
    unfold box
    calc
      _ = ∏ _i ∈ S, (x.a : ℝ) := by simp [hcard]
      _ ≤ ∏ i ∈ S, (1 + (x.rows i.succ : ℝ) / x.a) := by
        apply Finset.prod_le_prod₀ (fun _ _ ↦ x.a_pos.le)
        intro i hi
        have hi' : i.succ.val < h := by
          have hmem := (Finset.mem_filter.mp hi).2
          simpa [Fin.val_succ] using show i.val + 1 < h by omega
        have hrow : (x.a : ℝ)^2 ≤ (x.rows i.succ : ℝ) := by exact_mod_cast hrows i.succ hi'
        exact ((le_div_iff₀ x.a_pos).2 (by simpa only [pow_two] using hrow)).trans
          (le_add_of_nonneg_left zero_le_one)
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
        (fun _ _ ↦ by positivity) (fun i _ _ ↦ le_add_of_nonneg_right (by positivity))
  apply (le_div_iff₀ x.a_pos).2
  rwa [← pow_succ, show h - 2 + 1 = h - 1 by omega]


theorem box_div_le_power_of_long_prefix {r : ℕ} (x y : Configuration r)
    (ha : y.a = x.a) (hb : x.b ≤ x.a^2) {h : ℕ}
    (hh : 3 ≤ h) (hr : h ≤ r + 3)
    (hrows : ∀ i : Fin (r + 3), i.val < h → y.a^2 ≤ y.rows i) :
    x.box / x.a ≤ (2 : ℝ)^(r + 2) * (y.box / y.a)^(2 * r + 3) := by
  have hy : (1 : ℝ) ≤ y.a := by
    exact_mod_cast (show 1 ≤ y.a by have := y.a_ge_two; omega)
  have hle : (y.a : ℝ) ≤ y.box / y.a := calc
    _ = (y.a : ℝ)^1 := by simp
    _ ≤ _ := pow_le_pow_right₀ hy (show 1 ≤ h - 2 by omega)
    _ ≤ _ := y.box_div_ge_of_long_prefix hh hr hrows
  refine (x.box_div_le_of_square_degree hb).trans ?_
  rw [← ha]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ y.a_pos.le hle _) (by positivity)


/-- Retaining enough boxes after removing rectangles gives an admissible
configuration at the same inner degree. -/
theorem exists_configuration_from_reduced_gaps {r : ℕ} (x : Configuration r)
    {width : ℕ} {g k : ℕ → ℕ}
    (hgap : ∀ j < r + 3, rowGap x.rows j = g j + width * k j)
    (hwidth : x.a ∣ width)
    (hsize : x.a * x.a ≤ ∑ i, rowsFromGaps (r + 3) g i) :
    ∃ y : Configuration r, y.a = x.a ∧ y.rows = rowsFromGaps (r + 3) g ∧
      ∀ i, x.rows i = y.rows i + width * rowsFromGaps (r + 3) k i := by
  have hdiv : x.a ∣ ∑ i, x.rows i := by rw [x.size]; exact dvd_mul_right _ _
  obtain ⟨b, hb⟩ := dvd_size_reduced x.sorted hgap hwidth hdiv
  have ha : 0 < x.a := by have := x.a_ge_two; omega
  have hab : x.a ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ ha
    exact hsize.trans_eq hb
  exact ⟨{
    a := x.a
    b := b
    rows := rowsFromGaps (r + 3) g
    a_ge_two := x.a_ge_two
    a_le_b := hab
    sorted := rowsFromGaps_antitone _ _
    size := hb
  }, rfl, rfl, rows_eq_reduced_add_rectangles x.sorted hgap⟩

end Configuration
end Foulkes.FixedScale
