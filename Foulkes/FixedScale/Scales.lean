import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace Foulkes.FixedScale

abbrev Shape (r : ℕ) := Fin (r + 3) → ℕ

structure Configuration (r : ℕ) where
  a : ℕ
  b : ℕ
  rows : Shape r
  a_ge_two : 2 ≤ a
  a_le_b : a ≤ b
  sorted : Antitone rows
  size : ∑ i, rows i = a * b

namespace Configuration

variable {r : ℕ}

abbrev m (x : Configuration r) : ℝ := x.rows (Fin.succ (0 : Fin (r + 2)))
abbrev k (x : Configuration r) : ℝ := x.rows (Fin.succ (Fin.succ (0 : Fin (r + 1))))
def tail (x : Configuration r) : ℕ := ∑ i : Fin (r + 1), x.rows i.succ.succ

def Normal (x : Configuration r) : Prop :=
  (x.a : ℝ) < x.m ∧ 2 ≤ x.k ∧ x.a < x.b ∧ x.b - x.a ≤ x.tail

theorem a_pos (x : Configuration r) : (0 : ℝ) < x.a := by
  exact_mod_cast (show 0 < x.a by have := x.a_ge_two; omega)

theorem log_a_pos (x : Configuration r) : 0 < Real.log x.a :=
  Real.log_pos (by exact_mod_cast (show 1 < x.a by have := x.a_ge_two; omega))

theorem tail_le (x : Configuration r) : (x.tail : ℝ) ≤ (r + 1) * x.k := by
  unfold tail
  push_cast
  calc
    (∑ i : Fin (r + 1), (x.rows i.succ.succ : ℝ)) ≤ ∑ _i : Fin (r + 1), x.k :=
      Finset.sum_le_sum fun i _ ↦ by
        exact_mod_cast x.sorted (Fin.succ_le_succ_iff.mpr
          (Fin.succ_le_succ_iff.mpr (Fin.zero_le i)))
    _ = _ := by simp

theorem b_le (x : Configuration r) (hn : x.Normal) : (x.b : ℝ) ≤ x.a + (r + 1) * x.k := by
  have hgap : (x.b : ℝ) ≤ x.a + x.tail := by
    exact_mod_cast (show x.b ≤ x.a + x.tail by
      have := hn.2.2.2
      have := x.a_le_b
      omega)
  linarith [x.tail_le]

theorem two_m_le (x : Configuration r) : 2 * x.m ≤ (x.a : ℝ) * x.b := by
  have hm : x.rows (Fin.succ (0 : Fin (r + 2))) ≤ x.rows 0 :=
    x.sorted (Fin.zero_le _)
  have hs := x.size
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
  have h : 2 * x.rows (Fin.succ (0 : Fin (r + 2))) ≤ x.a * x.b := by omega
  exact_mod_cast h

noncomputable def box (x : Configuration r) : ℝ :=
  ∏ i : Fin (r + 2), (1 + (x.rows i.succ : ℝ) / x.a)

noncomputable def scaleProduct (x : Configuration r) (u : ℝ) : ℝ :=
  ∏ i : Fin (r + 2), max 1 ((x.rows i.succ : ℝ) / u)

theorem one_le_scaleProduct (x : Configuration r) (u : ℝ) :
    1 ≤ x.scaleProduct u :=
  Finset.one_le_prod₀ fun _ _ ↦ le_max_left _ _

theorem scaleProduct_antitone (x : Configuration r) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) : x.scaleProduct v ≤ x.scaleProduct u :=
  Finset.prod_le_prod₀ (fun _ _ ↦ le_trans zero_le_one (le_max_left _ _)) fun _ _ ↦
    max_le_max_left _ (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hu huv)

theorem continuousOn_scaleProduct (x : Configuration r) :
    ContinuousOn x.scaleProduct (Set.Ioi 0) := by
  unfold scaleProduct
  exact continuousOn_finsetProd _ fun i _ ↦
    ContinuousOn.sup continuousOn_const (continuousOn_const.div continuousOn_id fun _ hu ↦ ne_of_gt hu)

theorem existsUnique_scale (x : Configuration r) : ∃! u : ℝ, 0 < u ∧ u = x.scaleProduct u := by
  let v := x.scaleProduct 1
  have hv : 1 ≤ v := x.one_le_scaleProduct 1
  have hcont : ContinuousOn (fun u : ℝ ↦ u - x.scaleProduct u) (Set.Icc 1 v) :=
    (continuousOn_id.sub x.continuousOn_scaleProduct).mono fun _ hu ↦ zero_lt_one.trans_le hu.1
  have hleft : 1 - x.scaleProduct 1 ≤ 0 := sub_nonpos.mpr hv
  have hright : 0 ≤ v - x.scaleProduct v :=
    sub_nonneg.mpr (x.scaleProduct_antitone zero_lt_one hv)
  obtain ⟨u, hu, heq⟩ := intermediate_value_Icc hv hcont ⟨hleft, hright⟩
  refine ⟨u, ⟨zero_lt_one.trans_le hu.1, sub_eq_zero.mp heq⟩, ?_⟩
  intro w hw
  rcases lt_trichotomy w u with hlt | he | hlt
  · have hc := x.scaleProduct_antitone hw.1 hlt.le
    rw [← sub_eq_zero.mp heq, ← hw.2] at hc
    exact False.elim (not_le_of_gt hlt hc)
  · exact he
  · have hc := x.scaleProduct_antitone (zero_lt_one.trans_le hu.1) hlt.le
    rw [← sub_eq_zero.mp heq, ← hw.2] at hc
    exact False.elim (not_le_of_gt hlt hc)

noncomputable def scale (x : Configuration r) : ℝ := (x.existsUnique_scale.exists).choose

theorem scale_pos (x : Configuration r) : 0 < x.scale :=
  (x.existsUnique_scale.exists.choose_spec).1

theorem scale_eq (x : Configuration r) : x.scale = x.scaleProduct x.scale :=
  (x.existsUnique_scale.exists.choose_spec).2

theorem one_le_scale (x : Configuration r) : 1 ≤ x.scale := by
  rw [x.scale_eq]
  exact x.one_le_scaleProduct _

theorem box_split (x : Configuration r) :
    x.box = (1 + x.m / x.a) * ∏ i : Fin (r + 1), (1 + (x.rows i.succ.succ : ℝ) / x.a) := by
  unfold box
  rw [Fin.prod_univ_succ]

theorem m_div_a_le_box (x : Configuration r) : x.m / x.a ≤ x.box := by
  rw [x.box_split]
  have hrest : 1 ≤ ∏ i : Fin (r + 1), (1 + (x.rows i.succ.succ : ℝ) / x.a) :=
    Finset.one_le_prod₀ fun i _ ↦ le_add_of_nonneg_right (show (0 : ℝ) ≤ (x.rows i.succ.succ : ℝ) / x.a by positivity)
  calc
    x.m / x.a ≤ 1 + x.m / x.a := by linarith
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hrest

theorem m_mul_k_div_le_box (x : Configuration r) :
    (x.m / x.a) * (x.k / x.a) ≤ x.box := by
  rw [x.box_split, Fin.prod_univ_succ]
  have hrest : 1 ≤ ∏ i : Fin r, (1 + (x.rows i.succ.succ.succ : ℝ) / x.a) :=
    Finset.one_le_prod₀ fun i _ ↦ le_add_of_nonneg_right (show (0 : ℝ) ≤ (x.rows i.succ.succ.succ : ℝ) / x.a by positivity)
  have hm : x.m / x.a ≤ 1 + x.m / x.a := by linarith
  have hk : x.k / x.a ≤ 1 + x.k / x.a := by linarith
  exact (mul_le_mul hm hk (by positivity) (by positivity)).trans
    (by rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) hrest)

theorem scale_le_a_or_box (x : Configuration r) : x.scale ≤ x.a ∨ x.scale ≤ x.box := by
  by_cases h : x.scale ≤ x.a
  · exact Or.inl h
  · right
    rw [x.scale_eq]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one.trans (le_max_left _ _)) fun i _ ↦ ?_
    have hdiv : (x.rows i.succ : ℝ) / x.scale ≤ (x.rows i.succ : ℝ) / x.a :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) x.a_pos (le_of_not_ge h)
    exact max_le (le_add_of_nonneg_right (by positivity)) (by linarith)

theorem m_le_scale_sq (x : Configuration r) : x.m ≤ x.scale ^ 2 := by
  have h := x.scale_eq
  unfold scaleProduct at h
  rw [Fin.prod_univ_succ] at h
  have ht : 1 ≤ ∏ i : Fin (r + 1), max 1 ((x.rows i.succ.succ : ℝ) / x.scale) :=
    Finset.one_le_prod₀ fun _ _ ↦ le_max_left _ _
  have hm : x.m / x.scale ≤ x.scale := calc
    _ ≤ max 1 (x.m / x.scale) := le_max_right _ _
    _ ≤ _ := le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) ht
    _ = _ := h.symm
  simpa [pow_two] using (div_le_iff₀ x.scale_pos).mp hm

theorem sqrt_m_le_scale (x : Configuration r) : Real.sqrt x.m ≤ x.scale :=
  (Real.sqrt_le_left x.scale_pos.le).mpr x.m_le_scale_sq

theorem scale_eq_sqrt_of_k_le (x : Configuration r) (hm₀ : 1 ≤ x.m) (hk : x.k ≤ x.scale) :
    x.scale = Real.sqrt x.m := by
  have h := x.scale_eq
  unfold scaleProduct at h
  rw [Fin.prod_univ_succ] at h
  have ht : (∏ i : Fin (r + 1), max 1 ((x.rows i.succ.succ : ℝ) / x.scale)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ max_eq_left ((div_le_iff₀ x.scale_pos).2 ?_)
    rw [one_mul]
    have hrow : (x.rows i.succ.succ : ℝ) ≤ x.k := by
      exact_mod_cast x.sorted (Fin.succ_le_succ_iff.mpr
        (Fin.succ_le_succ_iff.mpr (Fin.zero_le i)))
    exact hrow.trans hk
  rw [ht, mul_one] at h
  rcases max_cases 1 (x.m / x.scale) with h1 | hm
  · rw [h1.1] at h
    have hml : x.m ≤ 1 := by
      simpa [h] using (div_le_iff₀ x.scale_pos).mp h1.2
    have hme : x.m = 1 := le_antisymm hml hm₀
    simp [h, hme]
  · rw [hm.1] at h
    have hsq : x.scale ^ 2 = x.m := by
      simpa [pow_two] using (eq_div_iff x.scale_pos.ne').mp h
    rw [← hsq, Real.sqrt_sq x.scale_pos.le]

noncomputable def aScale (x : Configuration r) : ℝ := x.m / x.scale

noncomputable def hScale (x : Configuration r) : ℝ := x.a / x.aScale

theorem hScale_eq (x : Configuration r) : x.hScale = (x.a : ℝ) * x.scale / x.m := by
  unfold hScale aScale
  rw [div_div_eq_mul_div]

end Configuration
end Foulkes.FixedScale
