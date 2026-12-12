import Foulkes.FixedScale.LargeBox.ShiftedLoad

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Foulkes.Finite Real
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A : ℝ}

def halve (α : Atom r d) : Atom r d :=
  ⟨Fin.cons (d-∑ i : Fin (r+2), α.val i.succ / 2)
    (fun i : Fin (r+2) => α.val i.succ / 2),by
      have ht := (mem_piAntidiag.mp α.property).1
      rw [Fin.sum_univ_succ] at ht
      have hl := sum_le_sum (s:=univ) fun (i : Fin (r+2)) _ => Nat.div_le_self (α.val i.succ) 2
      apply mem_piAntidiag.mpr
      simp only [Fin.sum_univ_succ (n:=r+2),Fin.cons_succ,Fin.cons_zero,mem_univ,implies_true,and_true]
      omega⟩

def parity (α : Atom r d) : Fin (r+2) → Fin 2 :=
  fun i => ⟨α.val i.succ % 2,Nat.mod_lt _ (by decide)⟩

theorem halve_injective :
    Function.Injective (fun α : Atom r d => (parity α,halve α)) := by
  intro α β h
  have he (i : Fin (r+2)) : α.val i.succ = β.val i.succ := by
    have hj : α.val i.succ % 2 = β.val i.succ % 2 :=
      congrArg Fin.val (congrFun (congrArg Prod.fst h) i)
    have hh : α.val i.succ / 2 = β.val i.succ / 2 :=
      congrArg (fun y : Atom r d => y.val i.succ) (congrArg Prod.snd h)
    omega
  have ha := (mem_piAntidiag.mp α.property).1
  have hb := (mem_piAntidiag.mp β.property).1
  rw [Fin.sum_univ_succ] at ha hb
  simp_rw [he] at ha
  apply Subtype.ext
  funext i
  cases i using Fin.cases with
  | zero => omega
  | succ i => exact he i

def distance (α : Atom r d) := ∑ i, (α.val i.succ:ℝ)/z.span i

theorem distance_nonneg (α : Atom r d) : 0 ≤ z.distance α :=
  sum_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (z.span_pos i).le

theorem halve_bound (hA : 1 ≤ A) (hn : (n:ℝ) ≤ A*z.block) (α : Atom r d) :
    affineColorLog α z.u z.v + z.distance α / (8*A) ≤
      ((r:ℝ)+2)/2 + affineColorLog (halve α) z.u z.v := by
  have hp := zero_lt_one.trans_le hA
  have ht (i : Fin (r+2)) :
      (α.val i.succ:ℝ)*z.v i.succ + (α.val i.succ:ℝ)/z.span i/(8*A) ≤
      1/2 + ((halve α).val i.succ:ℝ)*z.v i.succ := by
    have hl := z.span_bound hA hn i (show α.val i.succ ≤ d from
      (single_le_sum (f:=α.val) (fun _ _ => Nat.zero_le _) (mem_univ i.succ)).trans_eq
        (mem_piAntidiag.mp α.property).1)
    have hle : (α.val i.succ:ℝ)/z.span i/(8*A) ≤ (1-α.val i.succ*z.v i.succ)/2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [hl])
    have hh : (2:ℝ)*(halve α).val i.succ ≤ α.val i.succ := by
      exact_mod_cast (show 2*(α.val i.succ/2) ≤ α.val i.succ by omega)
    linarith only [hle,mul_le_mul_of_nonpos_right hh (z.v_nonpos i.succ)]
  have hsum := sum_le_sum (s:=univ) fun i _ => ht i
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_ofNat,← sum_div] at hsum
  simp only [distance,affineColorLog,Fin.sum_univ_succ (n:=r+2),z.eqs.1,mul_zero,zero_add]
  linarith only [hsum]

def momentBound (r : ℕ) := (2:ℝ)^(r+2)*exp (((r:ℝ)+2)/2)

/-- Joint exponential moment of all normalized tail coordinates. -/
theorem moment (hA : 1 ≤ A) (hn : (n:ℝ) ≤ A*z.block) :
    ∑ α : Atom r d, exp (affineColorLog α z.u z.v + z.distance α/(8*A)) ≤ momentBound r * n := by
  let F (p : (Fin (r+2) → Fin 2) × Atom r d) :=
    exp (((r:ℝ)+2)/2 + affineColorLog p.2 z.u z.v)
  have h : ∑ α : Atom r d, exp (affineColorLog α z.u z.v + z.distance α/(8*A)) ≤
      ∑ α, F (parity α,halve α) := sum_le_sum fun α _ => exp_le_exp.mpr (z.halve_bound hA hn α)
  rw [← sum_image halve_injective.injOn] at h
  refine h.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)).trans ?_)
  rw [Fintype.sum_prod_type]
  simp only [exp_add,← mul_sum,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  rw [← mul_assoc,mul_comm (exp _),momentBound]
  exact mul_le_mul_of_nonneg_left z.exp_count (by positivity : (0:ℝ) ≤ 2^(r+2)*exp (((r:ℝ)+2)/2))

end
end Foulkes.FixedScale.LargeBox.Saddle
