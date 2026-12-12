import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

namespace Foulkes.FixedScale

variable {ι : Type*}

noncomputable def multisetWeight (y : ι → ℝ) {n : ℕ} (s : Sym ι n) : ℝ :=
  (s.val.map y).prod

theorem multisetWeight_cons (y : ι → ℝ) {n : ℕ} (a : ι) (s : Sym ι n) :
    multisetWeight y (Sym.cons a s) = y a * multisetWeight y s := by
  change (Multiset.map y (a ::ₘ s.val)).prod = _
  simp [multisetWeight]

theorem multisetWeight_nonneg {y : ι → ℝ} (hy : ∀ a, 0 ≤ y a) {n : ℕ} (s : Sym ι n) :
    0 ≤ multisetWeight y s := by
  unfold multisetWeight
  exact Multiset.prod_nonneg fun z hz ↦ by
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hz
    exact hy a

variable [Fintype ι] [DecidableEq ι]

noncomputable def completeValue (y : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ s : Sym ι n, multisetWeight y s

theorem completeValue_nonneg {y : ι → ℝ} (hy : ∀ a, 0 ≤ y a) (n : ℕ) :
    0 ≤ completeValue y n :=
  Finset.sum_nonneg fun s _ ↦ multisetWeight_nonneg hy s

private def insertLetter (a : ι) (n : ℕ) : Sym ι n ↪ Sym ι (n + 1) :=
  ⟨Sym.cons a, fun s t h ↦ (Sym.cons_inj_right a s t).1 h⟩

private theorem sum_filter_mem {n : ℕ} (a : ι) (f : Sym ι (n + 1) → ℝ) :
    (∑ s ∈ Finset.univ.filter (fun s : Sym ι (n + 1) ↦ a ∈ s), f s) =
      ∑ s : Sym ι n, f (Sym.cons a s) := by
  have hmap : Finset.univ.map (insertLetter a n) =
      Finset.univ.filter (fun s : Sym ι (n + 1) ↦ a ∈ s) := by
    ext s
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨s, rfl⟩
      exact Sym.mem_cons_self a s
    · intro hs
      exact ⟨s.erase a hs, Sym.cons_erase hs⟩
  rw [← hmap, Finset.sum_map]
  rfl

theorem completeValue_mul_le_succ {y : ι → ℝ} (hy : ∀ a, 0 ≤ y a) (a : ι) (n : ℕ) :
    y a * completeValue y n ≤ completeValue y (n + 1) := by
  classical
  unfold completeValue
  simp_rw [Finset.mul_sum, ← multisetWeight_cons y a]
  rw [← sum_filter_mem a (multisetWeight y)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun s _ _ ↦ multisetWeight_nonneg hy s

private theorem sum_count {n : ℕ} (s : Sym ι n) :
    (∑ a : ι, (s.val.count a : ℝ)) = n := by
  have hn : (∑ a : ι, s.val.count a) = n := by
    calc
      _ = ∑ a ∈ s.val.toFinset, s.val.count a :=
        (Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦
          Multiset.count_eq_zero.mpr (by simpa using ha)).symm
      _ = _ := s.val.toFinset_sum_count_eq.trans s.property
  exact_mod_cast hn

theorem completeValue_marked (y : ι → ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * completeValue y (n + 1) =
      ∑ s : Sym ι n, ∑ a : ι, ((s.val.count a : ℝ) + 1) * y a * multisetWeight y s := by
  classical
  unfold completeValue
  rw [Finset.mul_sum]
  calc
    _ = ∑ s : Sym ι (n + 1), ∑ a : ι, (s.val.count a : ℝ) * multisetWeight y s := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_mul, sum_count]
      push_cast
      rfl
    _ = ∑ a : ι, ∑ s : Sym ι (n + 1), (s.val.count a : ℝ) * multisetWeight y s :=
      Finset.sum_comm
    _ = ∑ a : ι, ∑ s : Sym ι n, ((s.val.count a : ℝ) + 1) * y a * multisetWeight y s := by
      apply Finset.sum_congr rfl
      intro a _
      have hsum : (∑ s : Sym ι (n + 1), (s.val.count a : ℝ) * multisetWeight y s) =
          ∑ s ∈ Finset.univ.filter (fun s : Sym ι (n + 1) ↦ a ∈ s),
            (s.val.count a : ℝ) * multisetWeight y s := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro s _ hs
        have ha : a ∉ s := by simpa using hs
        rw [Multiset.count_eq_zero.mpr ha, Nat.cast_zero, zero_mul]
      rw [hsum, sum_filter_mem]
      apply Finset.sum_congr rfl
      intro s _
      change ((a ::ₘ s.val).count a : ℝ) * multisetWeight y (Sym.cons a s) = _
      simp only [Multiset.count_cons_self, Nat.cast_add, Nat.cast_one, multisetWeight_cons]
      ring
    _ = _ := Finset.sum_comm

theorem completeValue_succ_le {y : ι → ℝ} (hy : ∀ a, 0 ≤ y a)
    {M : ℝ} (hM : ∀ a, y a ≤ M) (n : ℕ) :
    completeValue y (n + 1) ≤ M * (((n : ℝ) + Fintype.card ι) / ((n : ℝ) + 1)) *
      completeValue y n := by
  classical
  have hn : 0 < (n : ℝ) + 1 := by positivity
  apply le_of_mul_le_mul_left _ hn
  rw [completeValue_marked]
  have hsum : (∑ s : Sym ι n, ∑ a : ι,
      ((s.val.count a : ℝ) + 1) * y a * multisetWeight y s) ≤
        ∑ s : Sym ι n, ∑ a : ι, ((s.val.count a : ℝ) + 1) * M * multisetWeight y s :=
    Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM a) (by positivity))
        (multisetWeight_nonneg hy s)
  apply hsum.trans_eq
  calc
    _ = ∑ s : Sym ι n, (((n : ℝ) + Fintype.card ι) * M) * multisetWeight y s := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, sum_count]
      simp
    _ = _ := by
      rw [← Finset.mul_sum, completeValue]
      field_simp


theorem completeValue_eq_hsymm_eval (y : ι → ℝ) (n : ℕ) :
    completeValue y n = MvPolynomial.eval y (MvPolynomial.hsymm ι ℝ n) := by
  unfold completeValue MvPolynomial.hsymm
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp [multisetWeight, ← Multiset.prod_hom']

theorem completeValue_mono_of_one_le {y : ι → ℝ} (hy : ∀ a, 0 ≤ y a)
    (a : ι) (ha : 1 ≤ y a) : Monotone (completeValue y) :=
  monotone_nat_of_le_succ fun n ↦
    (le_mul_of_one_le_left (completeValue_nonneg hy n) ha).trans
      (completeValue_mul_le_succ hy a n)

theorem completeValue_le_exp_steps {y : ι → ℝ} {B : ℝ}
    (hy : ∀ a, 0 ≤ y a) (hB : ∀ a, y a ≤ Real.exp B) (j k : ℕ) :
    completeValue y (j + k) ≤
      Real.exp ((B + (Fintype.card ι : ℝ) / ((j : ℝ) + 1)) * (k : ℝ)) * completeValue y j := by
  let K := B + (Fintype.card ι : ℝ) / ((j : ℝ) + 1)
  change completeValue y (j + k) ≤ Real.exp (K * (k : ℝ)) * completeValue y j
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : (j : ℝ) ≤ ((j + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right j k
    have hjp : 0 < (j : ℝ) + 1 := by positivity
    have hkp : 0 < (((j + k : ℕ) : ℝ) + 1) := by positivity
    have hf : ((((j + k : ℕ) : ℝ) + Fintype.card ι) / (((j + k : ℕ) : ℝ) + 1)) ≤
        Real.exp ((Fintype.card ι : ℝ) / ((j : ℝ) + 1)) := by
      rw [add_div]
      have hf₁ : (((j + k : ℕ) : ℝ) / (((j + k : ℕ) : ℝ) + 1)) ≤ 1 := by
        rw [div_le_one hkp]
        linarith
      have hf₂ : (Fintype.card ι : ℝ) / (((j + k : ℕ) : ℝ) + 1) ≤
          (Fintype.card ι : ℝ) / ((j : ℝ) + 1) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) hjp (by linarith)
      have he := Real.add_one_le_exp ((Fintype.card ι : ℝ) / ((j : ℝ) + 1))
      exact (add_le_add hf₁ hf₂).trans (by linarith only [he])
    calc
      completeValue y (j + (k + 1)) ≤ Real.exp B *
          ((((j + k : ℕ) : ℝ) + Fintype.card ι) / (((j + k : ℕ) : ℝ) + 1)) *
          completeValue y (j + k) := completeValue_succ_le hy hB (j + k)
      _ ≤ Real.exp K * completeValue y (j + k) := by
        unfold K
        rw [Real.exp_add]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hf (Real.exp_pos B).le) (completeValue_nonneg hy _)
      _ ≤ Real.exp K * (Real.exp (K * (k : ℝ)) * completeValue y j) :=
        mul_le_mul_of_nonneg_left ih (Real.exp_pos K).le
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add, Nat.cast_succ]
        congr 2
        ring

end Foulkes.FixedScale
