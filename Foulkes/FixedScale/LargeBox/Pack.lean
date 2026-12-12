import Foulkes.FixedScale.LargeBox.Trial

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Foulkes.Finite Real
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d)

include z in
theorem n_pos : (0:ℝ) < n := x.a_pos.trans_le (by exact_mod_cast z.hn)

include z in
theorem d_pos : 0 < d := by have := x.a_ge_two; have := z.hd; omega

def cap (_ : Saddle x n d) (i : Fin (r+2)) := ⌊weight x i.succ / (2*n)⌋₊
abbrev Index (z : Saddle x n d) := ∀ i : Fin (r+2), Fin (z.cap i + 1)

theorem index_bound (k : z.Index) (i : Fin (r+2)) :
    ((k i).val:ℝ) ≤ weight x i.succ / (2*n) :=
  (Nat.cast_le.mpr (Nat.le_of_lt_succ (k i).isLt)).trans
    (Nat.floor_le (div_nonneg (weight_pos _ _).le (by positivity)))

theorem sum_bound (k : z.Index) : ∑ i, (k i).val ≤ d := by
  have hsum := z.size
  rw [Fin.sum_univ_succ] at hsum
  have hn := z.n_pos
  have hle := sum_le_sum (s:=univ) (fun i _ => z.index_bound k i)
  rw [← sum_div] at hle
  have hu : ∑ i : Fin (r+2), weight x i.succ / (2*n) ≤ d := by
    rw [← sum_div, div_le_iff₀ (by positivity)]
    nlinarith only [hsum,weight_pos x 0, mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hn.le]
  rw [← sum_div] at hu
  exact_mod_cast hle.trans hu

def pack (k : z.Index) : InnerWeights (r+3) d :=
  ⟨Fin.cons (d - ∑ i, (k i).val) (fun i => (k i).val),mem_piAntidiag.mpr
    ⟨by rw [Fin.sum_univ_succ]; simpa using Nat.sub_add_cancel (z.sum_bound k),by simp⟩⟩

@[simp] theorem pack_succ (k : z.Index) (i : Fin (r+2)) :
    (z.pack k).val i.succ = (k i).val := by simp [pack]

theorem pack_injective : Function.Injective z.pack := by
  intro k j he
  funext i
  exact Fin.ext (by simpa using congrArg (fun a : InnerWeights (r+3) d => a.val i.succ) he)

theorem box_card {C : ℝ} (hC : 1 ≤ C) (ha : r+3 ≤ x.a) (hn : (n:ℝ) ≤ C*x.a) :
    x.box ≤ (1+4*C)^(r+2) * Fintype.card z.Index := by
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hlength (i : Fin (r+2)) : 1 + (x.rows i.succ:ℝ) / x.a ≤
      (1+4*C) * ((z.cap i:ℝ)+1) := by
    have h₀ := z.n_pos
    have hcap : weight x i.succ < ((z.cap i:ℝ)+1) * (2*n) :=
      (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
    have hscale := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (z.cap i:ℝ)+1)
    have h : (x.rows i.succ:ℝ) / x.a ≤ 4*C*((z.cap i:ℝ)+1) := by
      rw [div_le_iff₀ x.a_pos]
      linarith only [hcap,hscale,half_le_weight x ha i.succ]
    linarith only [Nat.cast_nonneg (α:=ℝ) (z.cap i),h]
  refine (prod_le_prod₀ (s:=univ) (fun i _ => by positivity)
    (fun i _ => hlength i)).trans_eq ?_
  simp [Fintype.card_pi,prod_mul_distrib,Index]

theorem pack_log_bound (k : z.Index) :
    z.u - cost x z.v/(2*n) ≤ affineColorLog (z.pack k) z.u z.v := by
  unfold cost affineColorLog
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (fun i => ((z.pack k).val i : ℝ)*z.v i), z.eqs.1,neg_zero,mul_zero,mul_zero,zero_add,zero_add]
  rw [sum_div,sub_eq_add_neg,← sum_neg_distrib]
  apply add_le_add_right
  apply sum_le_sum
  intro i _
  rw [pack_succ,mul_neg,neg_div,neg_neg,mul_div_right_comm]
  exact mul_le_mul_of_nonpos_right (z.index_bound _ _) (z.v_nonpos _)

theorem exp_count :
    ∑ α : InnerWeights (r+3) d, exp (affineColorLog α z.u z.v) ≤ n := by
  rw [← eulerSaddleEquations_count z.d_pos z.eqs z.size]
  apply sum_le_sum
  intro α _
  have he : exp (affineColorLog α z.u z.v) < 1 := exp_lt_one_iff.mpr (z.eqs.2.1 α)
  exact le_div_self (exp_pos _).le (sub_pos.mpr he) (sub_le_self _ (exp_pos _).le)

theorem count_lower :
    (Fintype.card z.Index:ℝ) * exp (z.u - cost x z.v/(2*n)) ≤ n := by
  let f := fun α : InnerWeights (r+3) d => exp (affineColorLog α z.u z.v)
  calc
    _ = ∑ _ : z.Index, exp (z.u - cost x z.v/(2*n)) := by simp
    _ ≤ ∑ k : z.Index, f (z.pack k) :=
      sum_le_sum fun k _ => exp_le_exp.mpr (z.pack_log_bound k)
    _ = ∑ α ∈ univ.image z.pack, f α := (sum_image z.pack_injective.injOn).symm
    _ ≤ ∑ α, f α := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)
    _ ≤ _ := z.exp_count

def gaugeBound (r : ℕ) (C : ℝ) := bound r + 2*(1+4*C)^(r+2)*C

theorem gauge {C : ℝ} (hC : 1 ≤ C) (ha : r+3 ≤ x.a) (hn : (n:ℝ) ≤ C*x.a)
    (hW : 2 ≤ x.volumeRatio) : |z.u + log x.volumeRatio| ≤ gaugeBound r C := by
  have hc := zero_lt_one.trans_le hC
  have h₀ : 0 < x.volumeRatio := lt_of_lt_of_le (by norm_num) hW
  have he : x.volumeRatio*x.a = x.box := div_mul_cancel₀ _ x.a_pos.ne'
  have ht := z.trial_bound hW he.ge
  have hnp := z.n_pos
  have hlow : 0 ≤ z.u + log x.volumeRatio + bound r :=
    nonneg_of_mul_nonneg_right (z.cost_nonneg.trans ht) hnp
  have hcost : cost x z.v/(2*n) ≤ (z.u + log x.volumeRatio + bound r)/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [ht]
  have upper : exp (z.u + log x.volumeRatio - cost x z.v/(2*n)) ≤ (1+4*C)^(r+2)*C := by
    rw [add_sub_right_comm,exp_add,exp_log h₀]
    apply le_of_mul_le_mul_right _ x.a_pos
    rw [mul_assoc,he,mul_assoc]
    calc
      _ ≤ exp (z.u - cost x z.v/(2*n))*((1+4*C)^(r+2)*Fintype.card z.Index) :=
        mul_le_mul_of_nonneg_left (z.box_card hC ha hn) (exp_pos _).le
      _ ≤ _ := by
        rw [mul_left_comm,mul_comm (exp _)]
        exact mul_le_mul_of_nonneg_left (z.count_lower.trans hn) (by positivity)
  have hu := (Real.add_one_le_exp _).trans upper
  unfold gaugeBound
  exact abs_le.mpr ⟨by linarith only [hlow,show 0 ≤ (1+4*C)^(r+2)*C by positivity],
    by linarith only [hu,hcost]⟩

end
end Foulkes.FixedScale.LargeBox.Saddle
