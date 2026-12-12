import Foulkes.FixedScale.FarTruncation
import Foulkes.FixedScale.GainComparison

open Filter Topology

namespace Foulkes.FixedScale

variable {r : ℕ}

/-- The retained partition has the same inner degree and is obtained by
shortening the first row or subtracting rectangles of the prescribed width. -/
def FarShapeReduction (c : ℕ) (x y : Configuration r) : Prop :=
  y.a = x.a ∧
    ((y.rows 0 ≤ x.rows 0 ∧ ∀ i : Fin (r + 2), y.rows i.succ = x.rows i.succ) ∨
      ∃ cuts : ℕ → ℕ, ∀ i, x.rows i = y.rows i + (c * x.a) * rowsFromGaps (r + 3) cuts i)

structure FarSequenceWitness (c : ℕ) (s : CaseSequence r) where
  target : CaseSequence r
  exponent : ℕ
  factor : ℝ
  factor_pos : 0 < factor
  comparable : UpperBound (fun n ↦ (target n).b) (fun n ↦ (target n).a)
  shape : ∀ᶠ n in atTop, FarShapeReduction c (s n) (target n)
  target_large_box : Tendsto (fun n ↦ (target n).box / (target n).a) atTop atTop
  source_box_bound : ∀ᶠ n in atTop,
    (s n).box / (s n).a ≤ factor * ((target n).box / (target n).a)^exponent
  target_degree_bound : ∀ᶠ n in atTop, (exponent + 2 : ℝ) * (s n).a ≤ (target n).b

private theorem exists_eventual_selection {α : Type*} {P : ℕ → α → Prop}
    (h : ∀ᶠ n in atTop, ∃ x, P n x) (z : ℕ → α) :
    ∃ y : ℕ → α, ∀ᶠ n in atTop, P n (y n) := by
  classical
  let y (n : ℕ) := if hn : ∃ x, P n x then hn.choose else z n
  exact ⟨y, h.mono fun n hn ↦ by simpa [y, hn] using hn.choose_spec⟩

private theorem tail_with_second_le {r : ℕ} (x : Configuration r) :
    x.rows (Fin.succ (0 : Fin (r + 2))) + (∑ i : Fin (r + 2), x.rows i.succ) ≤
      (r + 3) * x.rows (Fin.succ (0 : Fin (r + 2))) := by
  have h : (∑ i : Fin (r + 2), x.rows i.succ) ≤
      ∑ _ : Fin (r + 2), x.rows (Fin.succ (0 : Fin (r + 2))) :=
    Finset.sum_le_sum fun i _ ↦ x.sorted (Fin.succ_le_succ_iff.2 (Fin.zero_le i))
  simp at h
  change (∑ i : Fin (r + 2), x.rows i.succ) ≤ (r + 2) * x.rows (Fin.succ (0 : Fin (r + 2))) at h
  nlinarith only [h]

theorem first_row_far_witness {c : ℕ} {s : CaseSequence r}
    (hb : Tendsto (fun n ↦ ((s n).b : ℝ) / (s n).a) atTop atTop)
    (hm : UpperBound (fun n ↦ (s n).m) (fun n ↦ ((s n).a : ℝ)^2))
    (hW : Tendsto (fun n ↦ (s n).box / (s n).a) atTop atTop) :
    Nonempty (FarSequenceWitness c s) := by
  obtain ⟨C, -, hC⟩ := hm
  obtain ⟨A, hA⟩ := exists_nat_gt (max 3 (((r : ℝ) + 3) * C))
  have hA₂ : 3 ≤ A := by
    exact_mod_cast (le_max_left (3 : ℝ) (((r : ℝ) + 3) * C)).trans hA.le
  have hA₀ : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hrequired : ∀ᶠ n in atTop, ∃ y : Configuration r,
      y.a = (s n).a ∧ y.b = A * (s n).a ∧ y.rows 0 ≤ (s n).rows 0 ∧
      (∀ i : Fin (r + 2), y.rows i.succ = (s n).rows i.succ) ∧ y.box = (s n).box := by
    filter_upwards [(tendsto_atTop.1 hb) A, hC] with n hbn hmn
    have hd : A * (s n).a ≤ (s n).b := by exact_mod_cast (le_div_iff₀ (s n).a_pos).1 hbn
    have ht' : ((r : ℝ) + 3) * (s n).m ≤ (A : ℝ) * ((s n).a : ℝ)^2 := by
      calc
        _ ≤ ((r : ℝ) + 3) * (C * ((s n).a : ℝ)^2) :=
          mul_le_mul_of_nonneg_left hmn (by positivity)
        _ = (((r : ℝ) + 3) * C) * ((s n).a : ℝ)^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hA.le) (by positivity)
    have ht : (r + 3) * (s n).rows (Fin.succ (0 : Fin (r + 2))) ≤ A * (s n).a^2 := by
      exact_mod_cast ht'
    exact (s n).exists_first_row_reduction (by omega) hd ((tail_with_second_le (s n)).trans ht)
  obtain ⟨y, hy⟩ := exists_eventual_selection hrequired s
  refine ⟨⟨y, 1, 1, zero_lt_one, ⟨A, hA₀, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · exact hy.mono fun n hn ↦ by simp [hn.1, hn.2.1]
  · exact hy.mono fun n hn ↦ ⟨hn.1, Or.inl ⟨hn.2.2.1, hn.2.2.2.1⟩⟩
  · exact hW.congr' (hy.mono fun n hn ↦ by simp [hn.1, hn.2.2.2.2])
  · exact hy.mono fun n hn ↦ by simp [hn.1, hn.2.2.2.2]
  · exact hy.mono fun n hn ↦ by
      have hA₂' : (3 : ℝ) ≤ A := by exact_mod_cast hA₂
      rw [hn.2.1]
      push_cast
      norm_num
      exact mul_le_mul_of_nonneg_right hA₂' (s n).a_pos.le

private theorem second_large_box_ge_third (x : Configuration r)
    (hm : (x.a : ℝ)^2 ≤ x.m) : x.k / x.a ≤ x.box / x.a := by
  rw [x.box_split, Fin.prod_univ_succ]
  have hp : 1 ≤ ∏ i : Fin r, (1 + (x.rows i.succ.succ.succ : ℝ) / x.a) :=
    Finset.one_le_prod₀ fun i _ ↦ le_add_of_nonneg_right (by positivity)
  have hT : x.k / x.a ≤ (1 + x.k / x.a) *
      ∏ i : Fin r, (1 + (x.rows i.succ.succ.succ : ℝ) / x.a) :=
    (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_right (by positivity) hp)
  have hcoef : 1 ≤ (1 + x.m / x.a) / x.a := by
    have hm' := (le_div_iff₀ x.a_pos).2 (show (x.a : ℝ) * x.a ≤ x.m by simpa [pow_two] using hm)
    exact (le_div_iff₀ x.a_pos).2 (by linarith)
  exact hT.trans ((le_mul_of_one_le_left (by positivity) hcoef).trans_eq (by ring))

theorem third_row_div_tendsto_atTop_of_large_ratio {s : CaseSequence r}
    (hn : ∀ n, (s n).Normal) (hb : Tendsto (fun n ↦ ((s n).b : ℝ) / (s n).a) atTop atTop) :
    Tendsto (fun n ↦ (s n).k / (s n).a) atTop atTop := by
  have hc : 0 < 1 / (2 * ((r : ℝ) + 1)) := by positivity
  apply tendsto_atTop_mono' _ _ (hb.const_mul_atTop hc)
  filter_upwards [(tendsto_atTop.1 hb) 2] with n hbn
  let x := s n
  have hb₂ := (le_div_iff₀ x.a_pos).1 hbn
  have hxy := x.b_le (hn n)
  have h₁ : (x.b : ℝ) ≤ (2 * ((r : ℝ) + 1)) * x.k := by linarith
  calc
    _ = ((x.b : ℝ) / (2 * ((r : ℝ) + 1))) / x.a := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      ((div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using h₁)) x.a_pos.le


private theorem rowGap_one_eq {r : ℕ} (x : Configuration r) :
    rowGap x.rows 1 = x.rows (Fin.succ (0 : Fin (r + 2))) -
      x.rows (Fin.succ (Fin.succ (0 : Fin (r + 1)))) := by
  unfold rowGap paddedRow
  rw [dite_eq_left (show 1 < r + 3 by omega), dite_eq_left (show 1 + 1 < r + 3 by omega)]
  congr 1

theorem middle_row_far_witness {c : ℕ} {s : CaseSequence r}
    (hc : 0 < c) (hn : ∀ n, (s n).Normal)
    (hb : Tendsto (fun n ↦ ((s n).b : ℝ) / (s n).a) atTop atTop)
    (hm : Tendsto (fun n ↦ (s n).m / ((s n).a : ℝ)^2) atTop atTop)
    (hk : UpperBound (fun n ↦ (s n).k) (fun n ↦ ((s n).a : ℝ)^2)) :
    Nonempty (FarSequenceWitness c s) := by
  obtain ⟨C, -, hC⟩ := hk
  obtain ⟨A, hA⟩ := exists_nat_gt C
  let G := (r + 3)^2 * max A (3 + c)
  have hG : (0 : ℝ) < G := by
    have h : 0 < G :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (lt_of_lt_of_le (by omega) (le_max_right _ _))
    exact_mod_cast h
  have hy' : ∀ᶠ n in atTop, ∃ y : Configuration r, y.a = (s n).a ∧ 6 * (s n).a ≤ y.b ∧
      y.b ≤ G * (s n).a ∧ (∀ i : Fin (r + 1), y.rows i.succ.succ = (s n).rows i.succ.succ) ∧
      3 * (s n).a^2 ≤ y.rows (Fin.succ (0 : Fin (r + 2))) ∧
      ∃ cuts : ℕ → ℕ, ∀ i, (s n).rows i = y.rows i + (c * (s n).a) * rowsFromGaps (r + 3) cuts i := by
    filter_upwards [(tendsto_atTop.1 hm) (A + 3), hC] with n hmn hkn
    let x := s n
    have hk' : x.k ≤ (A : ℝ) * (x.a : ℝ)^2 :=
      hkn.trans (mul_le_mul_of_nonneg_right hA.le (sq_nonneg _))
    have hm' : ((A : ℝ) + 3) * (x.a : ℝ)^2 ≤ x.m :=
      (le_div_iff₀ (pow_pos x.a_pos 2)).1 hmn
    have hsort : x.rows (Fin.succ (Fin.succ (0 : Fin (r + 1)))) ≤ x.rows (Fin.succ (0 : Fin (r + 2))) :=
      x.sorted (Fin.succ_le_succ_iff.2 (Fin.zero_le _))
    have hgap : 3 * x.a^2 ≤ rowGap x.rows 1 := by
      have hh : (3 : ℝ) * (x.a : ℝ)^2 ≤ (rowGap x.rows 1 : ℝ) := by
        rw [rowGap_one_eq, Nat.cast_sub hsort]
        change (3 : ℝ) * (x.a : ℝ)^2 ≤ x.m - x.k
        nlinarith only [hm', hk']
      exact_mod_cast hh
    exact exists_middle_gap_reduction x hc (by exact_mod_cast hk') hgap
  obtain ⟨y, hy⟩ := exists_eventual_selection hy' s
  let γ : ℝ := 1 / (2 * ((r : ℝ) + 1))
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγb : ∀ᶠ n in atTop, γ * (s n).b ≤ (s n).k := by
    filter_upwards [(tendsto_atTop.1 hb) 2] with n hbn
    let x := s n
    have hb₂ := (le_div_iff₀ (s n).a_pos).1 hbn
    have hxy := (s n).b_le (hn n)
    have h₁ : (x.b : ℝ) ≤ (2 * ((r : ℝ) + 1)) * x.k := by linarith
    change (1 / (2 * ((r : ℝ) + 1))) * (x.b : ℝ) ≤ x.k
    rw [one_div_mul_eq_div]
    exact (div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using h₁)
  have hm_y : ∀ᶠ n in atTop, ((s n).a : ℝ)^2 ≤ (y n).m := by
    filter_upwards [hy] with n hn
    obtain ⟨_, _, _, _, hmy, _⟩ := hn
    exact_mod_cast (show (s n).a^2 ≤ (y n).rows (Fin.succ (0 : Fin (r + 2))) by omega)
  refine ⟨⟨y, 2, 2 / γ, by positivity, ⟨G, hG, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · exact hy.mono fun n hn ↦ by
      change ((y n).b : ℝ) ≤ (G : ℝ) * (y n).a
      rw [hn.1]
      exact_mod_cast hn.2.2.1
  · exact hy.mono fun n hn ↦ ⟨hn.1, Or.inr hn.2.2.2.2.2⟩
  · refine tendsto_atTop_mono' _ ?_ (third_row_div_tendsto_atTop_of_large_ratio hn hb)
    filter_upwards [hy, hm_y] with n hn hmy
    obtain ⟨ha, _, _, hrows, _, _⟩ := hn
    have hm' : ((y n).a : ℝ)^2 ≤ (y n).m := by simpa [ha] using hmy
    have hk' : (y n).k = (s n).k := by exact_mod_cast hrows 0
    simpa [ha, hk'] using second_large_box_ge_third (y n) hm'
  · filter_upwards [hy, hγb, hm_y] with n hn hkn hmy
    exact (s n).box_div_le_sq_of_preserved_tail (y n) hγ hn.1 hn.2.2.2.1 hkn hmy
  · exact hy.mono fun n hn ↦ by
      have h : 4 * (s n).a ≤ (y n).b := (Nat.mul_le_mul_right _ (by decide : 4 ≤ 6)).trans hn.2.1
      exact_mod_cast h


theorem exists_diverging_gap_subseq {s : CaseSequence r}
    (hk : Tendsto (fun n ↦ (s n).k / ((s n).a : ℝ)^2) atTop atTop) :
    ∃ j : ℕ, 2 ≤ j ∧ j < r + 3 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ (rowGap (s (φ n)).rows j : ℝ) / ((s (φ n)).a : ℝ)^2) atTop atTop := by
  classical
  let I := Finset.Ico 2 (r + 3)
  have hI : I.Nonempty := Finset.nonempty_Ico.mpr (by omega)
  have hex (n : ℕ) : ∃ j ∈ I, ∀ i ∈ I, rowGap (s n).rows i ≤ rowGap (s n).rows j :=
    Finset.exists_max_image I (rowGap (s n).rows) hI
  choose j hj hjmax using hex
  have hfreq : ∃ᶠ n in atTop, ∃ i ∈ I, j n = i :=
    (Eventually.of_forall fun n ↦ ⟨j n, hj n, rfl⟩).frequently
  obtain ⟨i, hi, hf⟩ := (frequently_exists_finset I).1 hfreq
  obtain ⟨φ, hφ, hφi⟩ := extraction_of_frequently_atTop hf
  obtain ⟨hi₀, hi₁⟩ := Finset.mem_Ico.1 hi
  refine ⟨i, hi₀, hi₁, φ, hφ, ?_⟩
  have hr : 0 < ((r : ℝ) + 1) := by positivity
  apply tendsto_atTop_mono (f := fun n ↦ (1 / ((r : ℝ) + 1)) *
    ((s (φ n)).k / ((s (φ n)).a : ℝ)^2)) _ ((hk.comp hφ.tendsto_atTop).const_mul_atTop (by positivity))
  intro n
  let x := s (φ n)
  have hkSum : x.rows (Fin.succ (Fin.succ (0 : Fin (r + 1)))) = ∑ k ∈ I, rowGap x.rows k := by
    rw [← paddedRow_eq_sum_gaps x.sorted (show 2 ≤ r + 3 by omega), paddedRow,
      dite_eq_left (show 2 < r + 3 by omega)]
    rfl
  have hmax : (∑ k ∈ I, rowGap x.rows k) ≤ (r + 1) * rowGap x.rows i := by
    calc
      _ ≤ ∑ _k ∈ I, rowGap x.rows i := Finset.sum_le_sum fun k hk ↦ by
        simpa [x, hφi n] using hjmax (φ n) k hk
      _ = _ := by
        have hcard : I.card = r + 1 := by dsimp [I]; rw [Nat.card_Ico]; omega
        simp [hcard]
  have hbound : x.k ≤ ((r : ℝ) + 1) * (rowGap x.rows i : ℝ) := by
    exact_mod_cast hkSum.trans_le hmax
  have h' : x.k / ((r : ℝ) + 1) ≤ (rowGap x.rows i : ℝ) :=
    (div_le_iff₀ hr).2 (by rw [mul_comm]; exact hbound)
  calc
    _ = (x.k / ((r : ℝ) + 1)) / (x.a : ℝ)^2 := by dsimp [x]; ring
    _ ≤ _ := div_le_div_of_nonneg_right h' (sq_nonneg _)

theorem large_row_far_witness {c : ℕ} {s : CaseSequence r}
    (hc : 0 < c) (ha : Tendsto (fun n ↦ (s n).a) atTop atTop)
    (hdegree : ∀ᶠ n in atTop, (s n).b ≤ (s n).a^2) {j : ℕ}
    (hj₀ : 2 ≤ j) (hj₁ : j < r + 3)
    (hgap : Tendsto (fun n ↦ (rowGap (s n).rows j : ℝ) / ((s n).a : ℝ)^2) atTop atTop) :
    Nonempty (FarSequenceWitness c s) := by
  let G := (r + 3)^2 * (2 * (r + 3) + c)
  have hG : (0 : ℝ) < G := by
    have h : 0 < G := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    exact_mod_cast h
  have hy' : ∀ᶠ n in atTop, ∃ y : Configuration r, y.a = (s n).a ∧
      4 * (r + 3) * (s n).a ≤ y.b ∧ y.b ≤ G * (s n).a ∧
      (∀ i : Fin (r + 3), i.val ≤ j → y.a^2 ≤ y.rows i) ∧
      ∃ cuts : ℕ → ℕ, ∀ i, (s n).rows i = y.rows i + (c * (s n).a) * rowsFromGaps (r + 3) cuts i := by
    filter_upwards [(tendsto_atTop.1 hgap) (2 * ((r : ℝ) + 3))] with n hgn
    have hg : 2 * (r + 3) * (s n).a^2 ≤ rowGap (s n).rows j := by
      exact_mod_cast (le_div_iff₀ (pow_pos (s n).a_pos 2)).1 hgn
    exact exists_large_gap_reduction (s n) hc hj₀ hj₁ hg
  obtain ⟨y, hy⟩ := exists_eventual_selection hy' s
  refine ⟨⟨y, 2*r + 3, (2 : ℝ)^(r + 2), by positivity, ⟨G,hG,?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · exact hy.mono fun n hn ↦ by
      change ((y n).b : ℝ) ≤ (G : ℝ) * (y n).a
      rw [hn.1]
      exact_mod_cast hn.2.2.1
  · exact hy.mono fun n hn ↦ ⟨hn.1, Or.inr hn.2.2.2.2⟩
  · refine tendsto_atTop_mono' _ ?_ ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ha)
    filter_upwards [hy] with n hn
    have hlong := (y n).box_div_ge_of_long_prefix (h := j + 1)
      (by omega) (by omega) (fun i hi ↦ hn.2.2.2.1 i (by omega))
    have ha₁ : (1 : ℝ) ≤ (y n).a := by exact_mod_cast (show 1 ≤ (y n).a by
      have := (y n).a_ge_two
      omega)
    change ((s n).a : ℝ) ≤ (y n).box / (y n).a
    rw [← hn.1]
    exact ((pow_one ((y n).a : ℝ)).symm.le.trans
      (pow_le_pow_right₀ ha₁ (show 1 ≤ j + 1 - 2 by omega))).trans hlong
  · filter_upwards [hy, hdegree] with n hn hb
    exact (s n).box_div_le_power_of_long_prefix (y n) hn.1 hb
      (h := j + 1) (by omega) (by omega) (fun i hi ↦ hn.2.2.2.1 i (by omega))
  · exact hy.mono fun n hn ↦ by
      have h : (2 * r + 3 + 2) * (s n).a ≤ (y n).b :=
        (Nat.mul_le_mul_right _ (by omega : 2 * r + 3 + 2 ≤ 4 * (r + 3))).trans hn.2.1
      exact_mod_cast h

theorem exists_far_witness_subseq {c : ℕ} {s : CaseSequence r}
    (hc : 0 < c) (ha : Tendsto (fun n ↦ (s n).a) atTop atTop)
    (hn : ∀ n, (s n).Normal)
    (hb : Tendsto (fun n ↦ ((s n).b : ℝ) / (s n).a) atTop atTop)
    (hW : Tendsto (fun n ↦ (s n).box / (s n).a) atTop atTop)
    (hdegree : ∀ᶠ n in atTop, (s n).b ≤ (s n).a^2) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (FarSequenceWitness c (s ∘ φ)) := by
  rcases bounded_or_subseq_tendsto_atTop (fun n ↦ (s n).m / ((s n).a : ℝ)^2)
    with ⟨C,hC,hm⟩ | ⟨φ,hφ,hm⟩
  · have hm' : UpperBound (fun n ↦ (s n).m) (fun n ↦ ((s n).a : ℝ)^2) :=
      ⟨C, hC, hm.mono fun n h ↦ (div_le_iff₀ (pow_pos (s n).a_pos 2)).1 h⟩
    exact ⟨id, strictMono_id, first_row_far_witness hb hm' hW⟩
  have hφ' := hφ.tendsto_atTop
  rcases bounded_or_subseq_tendsto_atTop (fun n ↦ (s (φ n)).k / ((s (φ n)).a : ℝ)^2)
    with ⟨C,hC,hk⟩ | ⟨ψ,hψ,hk⟩
  · have hk' : UpperBound (fun n ↦ (s (φ n)).k) (fun n ↦ ((s (φ n)).a : ℝ)^2) :=
      ⟨C, hC, hk.mono fun n h ↦ (div_le_iff₀ (pow_pos (s (φ n)).a_pos 2)).1 h⟩
    exact ⟨φ, hφ, middle_row_far_witness hc (fun n ↦ hn (φ n)) (hb.comp hφ') hm hk'⟩
  obtain ⟨j,hj₀,hj₁,ζ,hζ,hgap⟩ := exists_diverging_gap_subseq hk
  have hmono := hφ.comp (hψ.comp hζ)
  exact ⟨φ ∘ ψ ∘ ζ, hmono, large_row_far_witness hc (ha.comp hmono.tendsto_atTop)
    (hmono.tendsto_atTop.eventually hdegree) hj₀ hj₁ hgap⟩


def FarSourceLogInput (F : Configuration r → ℝ) : Prop :=
  ∀ s : CaseSequence r, Tendsto (fun n ↦ (s n).a) atTop atTop →
    Tendsto (fun n ↦ (s n).box / (s n).a) atTop atTop →
    ∃ C : ℝ, ∀ᶠ n in atTop, 0 < F (s n) →
      Real.log (F (s n)) ≤ (s n).a * Real.log ((s n).box / (s n).a) + C * (s n).a

def FarTargetLogInput (Q : Configuration r → ℝ) : Prop :=
  ∀ s : CaseSequence r, Tendsto (fun n ↦ (s n).a) atTop atTop →
    Tendsto (fun n ↦ (s n).box / (s n).a) atTop atTop →
    UpperBound (fun n ↦ (s n).b) (fun n ↦ (s n).a) →
    ∃ C : ℝ, ∀ᶠ n in atTop, 0 < Q (s n) ∧
      (s n).b * Real.log ((s n).box / (s n).a) - C * (s n).a ≤ Real.log (Q (s n))

def FarShapeMonotonicity (Q : Configuration r → ℝ) (c : ℕ) : Prop :=
  ∃ N : ℕ, ∀ x y : Configuration r, N ≤ x.a → FarShapeReduction c x y → Q y ≤ Q x

theorem Config_box_pos (x : Configuration r) : 0 < x.box :=
  Finset.prod_pos fun _ _ ↦ by positivity

theorem FarSequenceWitness.eventually_comparison {F Q : Configuration r → ℝ}
    {c : ℕ} {s : CaseSequence r} (w : FarSequenceWitness c s)
    (hF₀ : ∀ x, 0 ≤ F x) (hF₁ : ∀ x, 0 < F x → 1 ≤ F x)
    (hs : FarSourceLogInput F) (large : LargeBoxSaddleInput F Q)
    (hm : FarShapeMonotonicity Q c)
    (ha : Tendsto (fun n ↦ (s n).a) atTop atTop)
    (hbox : Tendsto (fun n ↦ (s n).box / (s n).a) atTop atTop) :
    ∀ᶠ n in atTop, F (s n) ≤ Q (s n) := by
  let y := w.target
  have ha' : Tendsto (fun n ↦ (y n).a) atTop atTop :=
    ha.congr' (w.shape.mono fun _ hn ↦ hn.1.symm)
  obtain ⟨B, hs⟩ := hs s ha hbox
  obtain ⟨C,hC,hcomp⟩ := w.comparable
  have hlt : ∀ᶠ n in atTop, (y n).a < (y n).b := by
    filter_upwards [w.shape,w.target_degree_bound] with n hn hd
    have hp := (s n).a_pos
    change (w.exponent+2 : ℝ) * (s n).a ≤ (y n).b at hd
    rw [hn.1]
    exact_mod_cast (show ((s n).a:ℝ) < (y n).b by nlinarith [Nat.cast_nonneg (α:=ℝ) w.exponent])
  obtain ⟨K,hK,hgain⟩ := eventually_largeBox_normalized_gain large
    (show 1 < C+1 by linarith) ha' hlt
    (hcomp.mono fun n hn => hn.trans (mul_le_mul_of_nonneg_right (by linarith) (y n).a_pos.le))
    w.target_large_box
  have hq : ∀ᶠ n in atTop,
      ((y n).b - ((y n).a:ℝ)) * Real.log ((y n).box / (y n).a) -
        (K*C) * (s n).a ≤ Real.log (Q (y n)) := by
    filter_upwards [hgain, w.shape,hcomp,hlt] with n hn hy hb hlt'
    obtain ⟨hF,_,hg⟩ := hn
    have hpos : (0:ℝ) < (y n).b - ((y n).a:ℝ) := sub_pos.mpr (by exact_mod_cast hlt')
    have hh := (le_div_iff₀ hpos).mp (le_sub_iff_add_le.mp (abs_le.mp hg).1)
    rw [← hy.1]
    have hlog := Real.log_nonneg (hF₁ _ hF)
    have hc := mul_le_mul_of_nonneg_left hb hK.le
    nlinarith only [hlog,hh,hc,mul_nonneg hK.le (y n).a_pos.le]
  have hdata : ∀ᶠ n in atTop, (0 : ℝ) ≤ (s n).a ∧ 0 ≤ F (s n) ∧
      0 < Q (y n) ∧ 0 < (s n).box / (s n).a ∧
      (s n).box / (s n).a ≤ w.factor * ((y n).box / (y n).a)^w.exponent ∧
      ((w.exponent : ℝ) + 1) * (s n).a ≤ (y n).b - ((y n).a:ℝ) := by
    filter_upwards [hgain, w.source_box_bound, w.target_degree_bound,w.shape] with n ht hw hn hy
    refine ⟨(s n).a_pos.le, hF₀ _, ht.2.1, div_pos (Config_box_pos _) (s n).a_pos, hw, ?_⟩
    rw [hy.1]
    change (w.exponent+2 : ℝ) * (s n).a ≤ (y n).b at hn
    linarith
  have he := eventually_far_comparison (d := w.exponent) (δ := 1)
    w.factor_pos zero_lt_one w.target_large_box hdata hs hq
  obtain ⟨N,hN⟩ := hm
  filter_upwards [he,w.shape,ha.eventually (eventually_ge_atTop N)] with n hn hshape hn'
  exact hn.trans (hN _ _ hn' hshape)

/-- The unbounded-degree-ratio regime follows from large-box gain, integrality,
the source estimate, square-range comparison and rectangle monotonicity. -/
theorem comparison_of_unbounded_degree_ratio {F Q : Configuration r → ℝ}
    {c : ℕ} (hc : 0 < c) (hsquare : ∀ x, x.a^2 < x.b → F x ≤ Q x)
    (hF₀ : ∀ x, 0 ≤ F x) (hF₁ : ∀ x, 0 < F x → 1 ≤ F x)
    (hs : FarSourceLogInput F) (large : LargeBoxSaddleInput F Q)
    (hm : FarShapeMonotonicity Q c)
    {s : CaseSequence r} (ha : Tendsto (fun n ↦ (s n).a) atTop atTop)
    (hn : ∀ n, (s n).Normal)
    (hbox : Tendsto (fun n ↦ (s n).box / (s n).a) atTop atTop)
    (hb : Tendsto (fun n ↦ ((s n).b : ℝ) / (s n).a) atTop atTop) :
    ∀ᶠ n in atTop, F (s n) ≤ Q (s n) := by
  apply eventually_of_subseq
  intro φ hφ
  have hφ' := hφ.tendsto_atTop
  by_cases hhigh : ∃ᶠ n in atTop, (s (φ n)).a^2 < (s (φ n)).b
  · obtain ⟨ψ, hψ, hdegree⟩ := extraction_of_frequently_atTop hhigh
    exact ⟨ψ, hψ, Eventually.of_forall fun n ↦ hsquare _ (hdegree n)⟩
  · have hlow : ∀ᶠ n in atTop, (s (φ n)).b ≤ (s (φ n)).a^2 :=
      (not_frequently.1 hhigh).mono fun _ h ↦ le_of_not_gt h
    obtain ⟨ψ, hψ, ⟨w⟩⟩ := exists_far_witness_subseq hc (ha.comp hφ')
      (fun n ↦ hn (φ n)) (hb.comp hφ') (hbox.comp hφ') hlow
    have hends := (hφ.comp hψ).tendsto_atTop
    exact ⟨ψ, hψ, w.eventually_comparison hF₀ hF₁ hs large hm (ha.comp hends) (hbox.comp hends)⟩

end Foulkes.FixedScale
