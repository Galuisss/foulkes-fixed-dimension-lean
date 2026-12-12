import Foulkes.FixedScale.Walls.Kernel

namespace Foulkes.FixedScale.Walls
open Finset
noncomputable section

def pairs (k : ℕ) := univ.filter (fun e : Fin k × Fin k => e.1 < e.2)

@[simp] theorem mem_pairs {k : ℕ} {e : Fin k × Fin k} : e ∈ pairs k ↔ e.1 < e.2 := by
  simp [pairs]

theorem prod_pairs {k : ℕ} {M : Type*} [CommMonoid M] (f : Fin k → Fin k → M) :
    ∏ e ∈ pairs k, f e.1 e.2 = ∏ i, ∏ j ∈ Ioi i, f i j := by
  simp only [pairs,prod_filter,Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  rw [← prod_filter]
  simp [show univ.filter (fun j => i < j) = Ioi i by ext; simp]

theorem prod_error {ι : Type*} (s : Finset ι) (f g : ι → ℂ) {B ε : ℝ}
    (hb : 0 ≤ B) (he : 0 ≤ ε) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) (hg : ∀ i ∈ s, ‖g i‖ ≤ B)
    (h : ∀ i ∈ s, ‖f i-g i‖ ≤ ε*B) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ s.card * ε * B^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hu (i) (hi : i ∈ s) : i ∈ insert a s := mem_insert_of_mem hi
    have hp := ih (fun i hi => hf i (hu i hi)) (fun i hi => hg i (hu i hi))
      (fun i hi => h i (hu i hi))
    have hk : ‖∏ i ∈ s, g i‖ ≤ B^s.card := by
      rw [norm_prod,← prod_const]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i hi => hg i (hu i hi))
    rw [prod_insert ha,prod_insert ha,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f a * ∏ i ∈ s, g i) _).trans ?_
    rw [← mul_sub,← sub_mul,norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (hf _ (mem_insert_self _ _)) hp (norm_nonneg _) hb)
      (mul_le_mul (h _ (mem_insert_self _ _)) hk (norm_nonneg _) (by positivity))).trans_eq ?_
    ring

end
end Foulkes.FixedScale.Walls

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Real Walls
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A δ : ℝ}
    {p : Fin (r+3) → ℂ} {i j : Fin (r+3)}

def pairScale (i j : Fin (r+3)) := z.gap i j + exp (z.v i)*z.inverseLength j

theorem pairScale_pos (h : z.Regular A) (hij : i < j) : 0 < z.pairScale i j :=
  add_pos (z.gap_pos h hij) (mul_pos (exp_pos _) (z.inverseLength_pos _))

theorem inverseLength_le (i) : z.inverseLength i ≤ 1 := inv_le_one_of_one_le₀ (z.length_ge _)

theorem radius_close (hA : 1 ≤ A) (hδ : Small r A δ) (hp : p ∈ disk z.v z.inverseLength δ)
    (i) : ‖p i - z.v i‖ ≤ z.inverseLength i := by
  have hd := hδ.pos
  have hm : δ ≤ 1 := by
    linarith only [scale_slack hA hδ,hd,mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) r)]
  exact (hp i).trans (mul_le_of_le_one_left (z.inverseLength_pos _).le hm)

theorem radius_exp (hA : 1 ≤ A) (hδ : Small r A δ) (hp : p ∈ disk z.v z.inverseLength δ)
    (i) : ‖Complex.exp (p i)‖ ≤ exp 1*exp (z.v i) := by
  rw [Complex.norm_exp,← exp_add,exp_le_exp]
  have he := (Complex.re_le_norm _).trans ((z.radius_close hA hδ hp i).trans (z.inverseLength_le i))
  rw [Complex.sub_re,Complex.ofReal_re] at he
  linarith

theorem radius_exp_error (hA : 1 ≤ A) (hδ : Small r A δ) (hp : p ∈ disk z.v z.inverseLength δ)
    (i) : ‖Complex.exp (p i) - (exp (z.v i):ℂ)‖ ≤
      2*z.inverseLength i*(exp 1*exp (z.v i)) := by
  rw [Complex.ofReal_exp]
  refine (exp_error (z.radius_exp hA hδ hp i) ?_).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (z.radius_close hA hδ hp i) (by norm_num)) (by positivity))
  rw [Complex.norm_exp,Complex.ofReal_re]
  exact le_mul_of_one_le_left (exp_pos _).le (one_le_exp_iff.mpr zero_le_one)

end
end Foulkes.FixedScale.LargeBox.Saddle
