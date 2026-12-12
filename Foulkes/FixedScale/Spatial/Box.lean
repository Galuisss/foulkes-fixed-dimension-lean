import Foulkes.FixedScale.Spatial.Geometric

namespace Foulkes.FixedScale.Spatial
open Finset Real Foulkes.Finite
noncomputable section

abbrev Atom (k d : ℕ) := InnerWeights (k+1) d
variable {k d : ℕ} {v : Fin k → ℝ} {u : ℝ}

def part (α : Atom k d) (i : Fin k) := α.val i.succ
def logAt (α : Atom k d) (u : ℝ) (v : Fin k → ℝ) := u + ∑ i, (part α i:ℝ)*v i
def parts (k d l : ℕ) := univ.filter (fun α : Atom k d => l ≤ ∑ i, part α i)
def width (v : Fin k → ℝ) (i : Fin k) := (1-exp (v i))⁻¹
def volume (v : Fin k → ℝ) := ∏ i, width v i
def load (S : Finset (Atom k d)) (u : ℝ) (v : Fin k → ℝ) (i : Fin k) :=
  ∑ α ∈ S, (part α i:ℝ)*binaryDensity (logAt α u v)

theorem part_total (α : Atom k d) : α.val 0 + ∑ i,part α i = d := by
  simpa only [Fin.sum_univ_succ (n:=k)] using! (mem_piAntidiag.mp α.property).1

theorem part_injective : Function.Injective (part (k:=k) (d:=d)) := by
  intro α β he
  have hα := part_total α
  rw [he] at hα
  apply Subtype.ext
  funext i
  cases i using Fin.cases with
  | zero => exact Nat.add_right_cancel (hα.trans (part_total β).symm)
  | succ i => exact congrFun he i

theorem part_le (α : Atom k d) (i : Fin k) : part α i ≤ d := by
  exact (single_le_sum (f:=part α) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    ((Nat.le_add_left _ _).trans_eq (part_total α))

theorem width_ge (hv : ∀ i, v i < 0) (i : Fin k) : 1 ≤ width v i :=
  one_le_inv₀ (sub_pos.mpr (exp_lt_one_iff.mpr (hv i))) |>.mpr (sub_le_self _ (exp_pos _).le)

theorem volume_ge (hv : ∀ i, v i < 0) : 1 ≤ volume v :=
  one_le_prod₀ fun i _ => width_ge hv i

theorem logAt_neg (hu : u ≤ 0) (hv : ∀ i, v i < 0) {α : Atom k d}
    (hl : 1 ≤ ∑ i, part α i) : logAt α u v < 0 := by
  have hex : ∃ i, 0 < part α i := by
    by_contra! he
    have hz := sum_eq_zero (s:=univ) (f:=part α) (fun i _ => Nat.eq_zero_of_le_zero (he i))
    omega
  obtain ⟨i,hi⟩ := hex
  exact add_neg_of_nonpos_of_neg hu (sum_neg' (fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hv j).le)
      ⟨i,mem_univ _,mul_neg_of_pos_of_neg (by exact_mod_cast hi) (hv i)⟩)

theorem box_sum (S : Finset (Atom k d)) (f : Fin k → ℕ → ℝ)
    (hf : ∀ i n, 0 ≤ f i n) :
    ∑ α ∈ S, ∏ i, f i (part α i) ≤ ∏ i, ∑ m ∈ range (d+1), f i m := by
  rw [prod_univ_sum]
  let F := fun g : Fin k → ℕ => ∏ i, f i (g i)
  change ∑ α ∈ S,F (part α) ≤ _
  rw [← sum_image part_injective.injOn]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => prod_nonneg (fun i _ => hf _ _))
  intro g hg
  obtain ⟨α,_,rfl⟩ := mem_image.mp hg
  exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.lt_succ_iff.mpr (part_le α _))

theorem logAt_exp (α : Atom k d) (u : ℝ) (v : Fin k → ℝ) (h : ℕ) :
    exp (logAt α u v)^(h+1) =
      exp u^(h+1) * ∏ j, (exp (v j)^(h+1))^(part α j) := by
  simp only [logAt,exp_add,exp_sum,exp_nat_mul,mul_pow,← prod_pow]
  congr 1
  apply prod_congr rfl;intro i _;rw [← pow_mul,← pow_mul,mul_comm]

theorem box_first (S : Finset (Atom k d)) (hu : u ≤ 0) (hv : ∀ i, v i < 0)
    (i : Fin k) (h : ℕ) :
    ∑ α ∈ S, (part α i:ℝ)*exp (logAt α u v)^(h+1) ≤
      (exp (v i)*width v i * volume v) * (1/((h:ℝ)+1)^2) := by
  let f (j : Fin k) (m : ℕ) := (if i=j then (m:ℝ) else 1) * (exp (v j)^(h+1))^m
  let a := exp (v i)*width v i / ((h:ℝ)+1)^2
  have h₁ (α : Atom k d) : (part α i:ℝ)*exp (logAt α u v)^(h+1) ≤
      ∏ j, f j (part α j) := by
    rw [logAt_exp]
    simp only [f,prod_mul_distrib,prod_ite_eq,mem_univ,ite_true]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr hu))) (Nat.cast_nonneg _)
  have h₂ (j : Fin k) : ∑ m ∈ range (d+1), f j m ≤
      (if i=j then a else 1) * width v j := by
    by_cases he : i=j
    · subst j
      simp only [f,ite_true]
      exact (geom_one (exp_pos _).le (exp_lt_one_iff.mpr (hv i)) h d).trans_eq
        (by unfold a width; rw [div_eq_mul_inv (exp _),← inv_pow];ring)
    · simpa [f,he,width] using geom_zero (exp_pos _).le (exp_lt_one_iff.mpr (hv j)) h d
  have hf (j : Fin k) (m) : 0 ≤ f j m := by unfold f;split_ifs <;> positivity
  refine (sum_le_sum (fun α _ => h₁ α)).trans ((box_sum S f hf).trans
    ((prod_le_prod₀ (fun j _ => sum_nonneg fun m _ => hf j m) (fun j _ => h₂ j)).trans_eq ?_))
  rw [prod_mul_distrib,prod_ite_eq,ite_eq_left (mem_univ i)]
  unfold a volume;ring

end
end Foulkes.FixedScale.Spatial
