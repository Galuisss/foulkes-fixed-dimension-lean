import Foulkes.FixedScale.Spatial.Box

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology
noncomputable section
variable {k d : ℕ} {v : Fin k → ℝ} {u : ℝ}

theorem density_series {a : ℝ} (ha : a < 0) :
    HasSum (fun h : ℕ => exp a ^ (h+1)) (binaryDensity a) := by
  simp only [pow_succ,binaryDensity,div_eq_inv_mul]
  exact (hasSum_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr ha)).mul_right _

theorem load_upper (S : Finset (Atom k d)) (hu : u ≤ 0) (hv : ∀ i, v i < 0)
    (i : Fin k) :
    load S u v i ≤ 2 * exp (v i)*width v i*volume v := by
  let f (α : Atom k d) (h : ℕ) := (part α i:ℝ)*exp (logAt α u v)^(h+1)
  have hs (α : Atom k d) : HasSum (f α) ((part α i:ℝ)*binaryDensity (logAt α u v)) := by
    by_cases hi : part α i = 0
    · simp [hi,f]
    have ht := (Nat.one_le_iff_ne_zero.mpr hi).trans
      (single_le_sum (f:=part α) (fun _ _ => Nat.zero_le _) (mem_univ i))
    exact (density_series (logAt_neg hu hv ht)).mul_left _
  have he := hasSum_sum (s:=S) fun α _ => hs α
  apply le_of_tendsto he.tendsto_sum_nat
  apply Eventually.of_forall
  intro m
  have h₁ := zero_lt_one.trans_le (width_ge hv i)
  have h₂ := zero_lt_one.trans_le (volume_ge hv)
  have ht := sum_le_sum (s:=range m) fun h _ => box_first S hu hv i h
  rw [← mul_sum] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_left (sum_inv_shift_sq m) (by positivity)).trans_eq (by ring))

theorem width_div (hv : ∀ i, v i < 0) (i : Fin k) :
    exp (v i) * width v i = width v i-1 := by
  have ht := sub_pos.mpr (exp_lt_one_iff.mpr (hv i))
  unfold width
  field_simp;ring

theorem load_width (S : Finset (Atom k d)) (hu : u ≤ 0) (hv : ∀ i, v i < 0)
    (i : Fin k) :
    load S u v i ≤ 2*(width v i-1)*volume v := by
  simpa only [mul_assoc 2 (exp _) (width _ _),width_div hv] using load_upper S hu hv i

theorem width_anti {i j : Fin k} (hv : ∀ i, v i < 0) (h : v j ≤ v i) :
    width v j ≤ width v i :=
  inv_anti₀ (sub_pos.mpr (exp_lt_one_iff.mpr (hv i))) (sub_le_sub_left (exp_le_exp.mpr h) 1)

theorem width_upper (hv : ∀ i, v i < 0) (i : Fin k) :
    (-v i)*(width v i-1) ≤ 1 := by
  rw [← width_div hv,width,← mul_assoc,← div_eq_mul_inv,div_le_one
    (sub_pos.mpr (exp_lt_one_iff.mpr (hv i)))]
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (-v i)) (exp_pos (v i)).le
  rw [← exp_add,neg_add_cancel,exp_zero] at he
  linarith only [he]

theorem width_lower (hv : ∀ i, v i < 0) (i : Fin k) : 1 ≤ (-v i)*width v i := by
  rw [width,← div_eq_mul_inv,le_div_iff₀ (sub_pos.mpr (exp_lt_one_iff.mpr (hv i)))]
  linarith only [add_one_le_exp (v i)]

end
end Foulkes.FixedScale.Spatial
