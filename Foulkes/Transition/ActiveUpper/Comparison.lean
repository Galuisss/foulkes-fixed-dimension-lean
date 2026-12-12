import Foulkes.Transition.ActiveUpper.Pressure
import Foulkes.Transition.ActiveGapReal.Shell

namespace Foulkes.FixedScale.Transition.ActiveUpper

open Finset Real Foulkes.Finite Foulkes.TailStability Parts Spatial ActiveGapReal

noncomputable section

/-- Logarithmic cost of the Weyl bound and the empty and singleton factors. -/
def upperCost (r n : ℕ) : ℝ :=
  log ((r+2).factorial:ℝ)+(r+2:ℝ)*log 2+(r+3:ℝ)*log ((n:ℝ)+1)

/-- Positive-point upper bound for every admissible trimmed multiplicity.
Only the nonsingleton pressure enters the exponential action. -/
theorem M_le_exp_finiteAction {r : ℕ} (q : Configuration r) (hq : q.Legal) {n d : ℕ}
    (hn : q.a ≤ n) (hd : q.a ≤ d) {u : ℝ} (hu : u ≤ 0) {v : Fin (r+2) → ℝ}
    (hv : ∀ i, v i < 0) (hanti : Antitone v) :
    q.M n d ≤ exp (finiteAction q n d u v+upperCost r n) := by
  let y (i : Fin (r+2)) := exp (v i)
  let w := ∑ i, (q.rows i.succ:ℝ)*v i
  have hEval := M_eval_le q hq hn hd (y:=y) (fun _ ↦ exp_pos _) (fun _ _ hij ↦ exp_le_exp.mpr (hanti hij))
  have hw : (∏ i, y i^q.rows i.succ) = exp w := by
    simp only [y,w,exp_sum,exp_nat_mul]
  rw [hw] at hEval
  have hy (i : Fin (r+2)) : 1+y i ≤ 2 := by
    linarith only [exp_le_one_iff.mpr (hv i).le]
  have hProd : (∏ i, (1+y i)) ≤ (2:ℝ)^(r+2) := by
    refine (prod_le_prod₀ (fun i _ ↦ add_nonneg zero_le_one (exp_pos _).le) (g:=fun _ ↦ 2) (fun i _ ↦ hy i)).trans_eq ?_
    simp only [prod_const,card_univ,Fintype.card_fin]
  have hPos : 0 ≤ (firstRowPlethysm (r+2) d n).eval₂ (Int.castRingHom ℝ) y := by
    rw [firstRowPlethysm_eval,completeWeight_eq_sum_piAntidiag]
    exact sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ pow_nonneg (prod_nonneg fun i _ ↦ pow_nonneg (exp_pos _).le _) _
  have he := (mul_le_mul_of_nonneg_right (hEval.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hProd (Nat.cast_nonneg _)) hPos)) (exp_pos (u*n)).le)
  have hP := firstRow_eval_mul_le_nonsingletons n d hu hv
  have hB : 0 ≤ ((r+2).factorial:ℝ)*(2:ℝ)^(r+2) := by positivity
  have he' : q.M n d * exp (w+u*n) ≤
      ((r+2).factorial:ℝ)*(2:ℝ)^(r+2)*(((n:ℝ)+1)^(r+3)* exp (finitePressure d u v)) := by
    rw [exp_add,← mul_assoc]
    refine he.trans ?_
    calc
      _ = ((r+2).factorial:ℝ)*2^(r+2)*(exp (u*n)*(firstRowPlethysm (r+2) d n).eval₂ (Int.castRingHom ℝ) y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hP hB
  have hC : exp (upperCost r n) = ((r+2).factorial:ℝ)*(2:ℝ)^(r+2)*((n:ℝ)+1)^(r+3) := by
    unfold upperCost
    rw [exp_add,exp_add,exp_log (Nat.cast_pos.mpr (Nat.factorial_pos _))]
    have hN : (0:ℝ) < (n:ℝ)+1 := by positivity
    have hc₁ : (r+2:ℝ) = ((r+2:ℕ):ℝ) := by push_cast; rfl
    have hc₂ : (r+3:ℝ) = ((r+3:ℕ):ℝ) := by push_cast; rfl
    rw [hc₁,hc₂,exp_nat_mul,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2),exp_log hN]
  have hW : -w ≤ ∑ i, ActiveReal.loads q i*(-v i) := by
    unfold w
    rw [← sum_neg_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_right (ActiveReal.loads_bounds q i).1 (neg_nonneg.mpr (hv i).le)
  have hh : q.M n d ≤ exp (finitePressure d u v+upperCost r n-(w+u*n)) := by
    rw [exp_sub,le_div_iff₀ (exp_pos _)]
    refine he'.trans_eq ?_
    rw [exp_add,hC]
    ring
  refine hh.trans (exp_le_exp.mpr ?_)
  unfold finiteAction objective finitePressure at *
  linarith only [hW]

/-- A distant source is evaluated at the shortened target contour. -/
theorem M_source_le_exp_at_target {r : ℕ} (q : Configuration r) (hq : q.Legal) (n : ℕ)
    {u : ℝ} (hu : u ≤ 0) {v : Fin (r+2) → ℝ} (hv : ∀ i, v i < 0) (hanti : Antitone v) :
    q.sourceMultiplicity ≤ exp (finiteAction q n q.a u v - ((n:ℝ)-q.a)*(-u) +
      (finitePressure q.b u v-finitePressure q.a u v)+upperCost r q.a) := by
  rw [← q.M_source]
  refine (M_le_exp_finiteAction q hq le_rfl q.a_le_b hu hv hanti).trans_eq ?_
  congr 1
  linarith only [same_point_gain q n q.a q.b u v]

theorem M_source_le_exp_at_target_shell {r : ℕ} (q : Configuration r) (hq : q.Legal) (n : ℕ)
    {u : ℝ} (hu : u ≤ 0) {v : Fin (r+2) → ℝ} (hv : ∀ i, v i < 0) (hanti : StrictAnti v) :
    q.sourceMultiplicity ≤ exp (finiteAction q n q.a u v - ((n:ℝ)-q.a)*(-u) +
      min ((q.b-q.a:ℕ):ℝ) (width v 0) *
        (largestShellWeight q.a u v/(1-largestShellWeight q.a u v))*colorFactor v+upperCost r q.a) := by
  refine (M_source_le_exp_at_target q hq n hu hv hanti.antitone).trans (exp_le_exp.mpr ?_)
  have ha : 1 ≤ q.a := (by decide : 1 ≤ 2).trans q.a_ge_two
  have he := finitePressure_shell_bound (v:=v) ha q.a_le_b hu (hv 0) (fun i ↦ hanti (Fin.succ_pos i))
  linarith only [he]

end
end Foulkes.FixedScale.Transition.ActiveUpper
