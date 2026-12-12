import Foulkes.FixedScale.Spatial.Upper
import Foulkes.Transition.Box.Geometry

namespace Foulkes.FixedScale.Spatial
open Finset Real
open Transition.Box (Rectangle)
noncomputable section
variable {r d : ℕ} {v : Fin (r+2) → ℝ} {u : ℝ}

def steps (v : Fin (r+2) → ℝ) (i) := ⌊width v i⌋₊
theorem steps_pos (hv : ∀ i, v i < 0) (i) : 0 < steps v i :=
  Nat.floor_pos.mpr (width_ge hv i)
theorem steps_le (hv : ∀ i, v i < 0) (i) : (steps v i:ℝ) ≤ width v i :=
  Nat.floor_le (zero_le_one.trans (width_ge hv i))
theorem le_steps (hv : ∀ i, v i < 0) (i) : width v i ≤ 2*steps v i := by
  have he : (1:ℝ) ≤ steps v i := by exact_mod_cast (steps_pos hv i)
  linarith only [he,show width v i < (steps v i:ℝ)+1 from Nat.lt_floor_add_one _]

def Fits (v : Fin (r+2) → ℝ) (d : ℕ) := 2*(2+∑ i,steps v i) ≤ d

def filled (hv : ∀ i, v i < 0) (hd : Fits v d) : Rectangle r d where
  width := steps v
  width_pos := steps_pos hv
  anchor := 0
  offset := 2
  offset_pos := by decide
  room := hd

theorem covers (hv : ∀ i, v i < 0) (hd : Fits v d) :
    (filled hv hd).Coverage (parts (r+2) d 2) := by
  apply Rectangle.coverage_of_anchor
  intro α hα
  exact mem_filter.mpr ⟨mem_univ _,le_trans hα (single_le_sum (f:=part α)
    (fun _ _ => Nat.zero_le _) (mem_univ 0))⟩

theorem filled_size (hv : ∀ i, v i < 0) (hd : Fits v d) :
    volume v ≤ 2^(r+2) * (Fintype.card (filled hv hd).Grid:ℝ) := by
  have ht := prod_le_prod₀ (s:=univ) (fun i _ => zero_le_one.trans (width_ge hv i))
    (fun i _ => le_steps hv i)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at ht
  rw [Rectangle.card_grid,Nat.cast_prod]
  exact ht

theorem step_decay (hv : ∀ i, v i < 0) (i) {m : ℕ} (hm : m < steps v i) :
    -1 ≤ (m:ℝ)*v i := by
  have ht : (m:ℝ)+1 ≤ steps v i := by exact_mod_cast hm
  linarith only [width_upper hv i,mul_le_mul_of_nonpos_right (ht.trans (steps_le hv i)) (hv i).le]

theorem filled_lower (hv : ∀ i, v i < 0) (hd : Fits v d) (u : ℝ)
    (i : Fin (r+2)) (a : (filled hv hd).Grid) :
    u+2*v 0-((r:ℝ)+3)+v i ≤
      logAt ((filled hv hd).shifted i (steps v i) le_rfl a) u v := by
  have he := sum_le_sum (s:=univ) fun j _ => step_decay hv j (a j).isLt
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat] at he
  have ht := step_decay hv i (m:=steps v i - 1) (Nat.sub_lt (steps_pos hv i) zero_lt_one)
  rw [Nat.cast_sub (show 1 ≤ steps v i from steps_pos hv i),Nat.cast_one] at ht
  change _ ≤ u + ∑ j : Fin (r+2), (((a j).val + Rectangle.translation 0 2 j + Rectangle.translation i (steps v i) j:ℕ):ℝ) * v j
  simp only [Rectangle.translation,
    Nat.cast_add,Nat.cast_ite,Nat.cast_zero,add_mul,ite_mul,zero_mul,sum_add_distrib,
    sum_ite_eq',mem_univ,ite_true]
  change _ ≤ u + ((∑ j, ((a j).val:ℝ)*v j) + (↑(2:ℕ):ℝ)*v 0 + (steps v i:ℝ)*v i)
  push_cast
  linarith only [he,ht]

theorem density_ge {a : ℝ} (ha : a < 0) : exp a ≤ binaryDensity a :=
  le_div_self (exp_pos _).le (sub_pos.mpr (exp_lt_one_iff.mpr ha)) (sub_le_self _ (exp_pos _).le)

theorem load_lower (hv : ∀ i, v i < 0) (hd : Fits v d) (hu : u ≤ 0)
    (i : Fin (r+2)) :
    exp (u+2*v 0-((r:ℝ)+3)) * (width v i-1) * volume v ≤
      2^(r+3)*load (parts (r+2) d 2) u v i := by
  let R := filled hv hd
  let f := fun α : Atom (r+2) d => (part α i:ℝ)*binaryDensity (logAt α u v)
  let T := fun a : R.Grid => R.shifted i (steps v i) le_rfl a
  have ha (α) (hα : α ∈ parts (r+2) d 2) := logAt_neg hu hv
    (show 1 ≤ ∑ j,part α j from (by decide : 1 ≤ 2).trans (mem_filter.mp hα).2)
  have ht (a) : T a ∈ parts (r+2) d 2 := (covers hv hd).2.2 _ _ _ _
  have hsum : ∑ a, f (T a) ≤ load (parts (r+2) d 2) u v i := by
    have hinj : Function.Injective T := R.shifted_injective i le_rfl
    rw [← sum_image hinj.injOn]
    apply sum_le_sum_of_subset_of_nonneg
    · exact image_subset_iff.mpr (fun a _ => ht a)
    · exact fun α hα _ => mul_nonneg (Nat.cast_nonneg _) ((exp_pos _).le.trans (density_ge (ha _ hα)))
  let P := exp (u+2*v 0-((r:ℝ)+3))
  have hpoint (a) : (steps v i:ℝ)*(P*exp (v i)) ≤ f (T a) := by
    have hle : steps v i ≤ part (T a) i := by
      change steps v i ≤ R.coordinates a i + Rectangle.translation i (steps v i) i
      simp [Rectangle.translation]
    have hq := exp_le_exp.mpr (filled_lower hv hd u i a)
    rw [exp_add] at hq
    exact mul_le_mul (Nat.cast_le.mpr hle) (hq.trans (density_ge (ha _ (ht a))))
      (by unfold P;positivity) (Nat.cast_nonneg _)
  have h₁ := (sum_le_sum (s:=univ) (fun a _ => hpoint a)).trans hsum
  rw [sum_const,card_univ,nsmul_eq_mul] at h₁
  rw [← width_div hv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have h₃ := mul_le_mul (le_steps hv i) (filled_size hv hd) (zero_le_one.trans (volume_ge hv))
    (by positivity)
  rw [pow_succ _ (r+2)]
  unfold P
  linarith only [mul_le_mul_of_nonneg_left h₃
    (mul_nonneg (exp_pos (u+2*v 0-((r:ℝ)+3))).le (exp_pos (v i)).le)]

end
end Foulkes.FixedScale.Spatial
