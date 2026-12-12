import Foulkes.Transition.Box.Radii
import Foulkes.FixedScale.Spatial.Box

namespace Foulkes.FixedScale.Transition.Box
open Finset Foulkes.Finite Real
noncomputable section

variable {r d : ℕ}

/-- A differentiated short row contributes its occurrence factor once,
independently of the number of derivatives in that row. -/
def occurrence (e : ℝ) (k : ℕ) := if k=0 then 1 else e

def momentCoefficient (c U : ℝ) (k : ℕ) :=
  if k=0 then 1 else U*exp c*((2/c)^k*k.factorial)

theorem occurrence_nonneg {e : ℝ} (he : 0 ≤ e) (k : ℕ) : 0 ≤ occurrence e k := by
  unfold occurrence
  split <;> positivity

theorem momentCoefficient_nonneg {U : ℝ} (hU : 0 ≤ U) (c : ℝ) (k : ℕ)
    (hc : 0 < c) : 0 ≤ momentCoefficient c U k := by
  unfold momentCoefficient
  split <;> positivity

theorem row_moment_le {M v e c U : ℝ} (hM : 1 ≤ M) (hc : 0 < c) (hU : 0 ≤ U) (he : 0 ≤ e)
    (hv : v ≤ -(c/M)) (hve : exp v ≤ U*e) (n k : ℕ) :
    ((n:ℝ)/M)^k*exp ((n:ℝ)*v) ≤
      momentCoefficient c U k * occurrence e k * exp (-(c/(2*M))*(n:ℝ)) := by
  have hM' := zero_lt_one.trans_le hM
  have hn := Nat.cast_nonneg (α:=ℝ) n
  by_cases hk : k=0
  · have hzero : momentCoefficient c U 0 * occurrence e 0 = 1 := by simp [momentCoefficient,occurrence]
    simp only [hk,hzero,pow_zero,one_mul]
    apply exp_le_exp.mpr
    have hhalf : -(c/M) ≤ -(c/(2*M)) := by
      exact neg_le_neg (div_le_div_of_nonneg_left hc.le hM'
        (show M ≤ 2*M by linarith only [hM']))
    exact (mul_le_mul_of_nonneg_left (hv.trans hhalf) hn).trans_eq (mul_comm _ _)
  simp only [momentCoefficient,occurrence,ite_eq_right hk]
  cases n with
  | zero => simp only [Nat.cast_zero,zero_div,zero_pow hk,zero_mul]; positivity
  | succ n =>
    have hpow := pow_div_factorial_le_exp (c/2*((n+1:ℕ):ℝ)/M)
      (by positivity : 0 ≤ c/2*((n+1:ℕ):ℝ)/M) k
    have heq : c/2*((n+1:ℕ):ℝ)/M = (((n+1:ℕ):ℝ)/M)/(2/c) := by
      field_simp
    rw [heq,div_pow,div_div] at hpow
    have hp := (div_le_iff₀ (by positivity : 0 < (2/c)^k*(k.factorial:ℝ))).mp hpow
    have hv' : exp ((n:ℝ)*v) ≤ exp (c - (c/M)*((n+1:ℕ):ℝ)) := by
      apply exp_le_exp.mpr
      have hl := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) n)
      have hh := div_le_self hc.le hM
      push_cast
      linarith only [hl,hh]
    rw [Nat.cast_succ,add_mul,one_mul,exp_add]
    have hv'' : exp ((n:ℝ)*v)*exp v ≤ exp (c-(c/M)*((n+1:ℕ):ℝ))*(U*e) :=
      mul_le_mul hv' hve (exp_pos _).le (exp_pos _).le
    simp only [Nat.cast_succ] at hp heq
    refine (mul_le_mul hp hv'' (by positivity) (by positivity)).trans_eq ?_
    rw [← heq]
    push_cast
    calc
      _ = U*(2/c)^k*(k.factorial:ℝ)*e *
          exp ((c/2*((n:ℝ)+1)/M) + (c-c/M*((n:ℝ)+1))) := by rw [exp_add]; ring
      _ = _ := by
        rw [show c/2*((n:ℝ)+1)/M + (c-c/M*((n:ℝ)+1)) =
          c + (-(c/(2*M))*((n:ℝ)+1)) by ring,exp_add]
        ring

theorem inv_geom_gap_le {c M : ℝ} (hc : 0 < c) (hM : 1 ≤ M) :
    (1-exp (-(c/(2*M))))⁻¹ ≤ (1+2/c)*M := by
  let t := c/(2*M)
  have hM' := zero_lt_one.trans_le hM
  have ht : 0 < t := by unfold t; positivity
  have hgap : 0 < 1-exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  have h := add_one_le_exp t
  have hh : exp (-t) ≤ (1+t)⁻¹ := by
    rw [exp_neg]
    apply inv_anti₀ (by positivity)
    linarith only [h]
  have hl : t/(1+t) ≤ 1-exp (-t) := by
    refine le_trans ?_ (sub_le_sub_left hh _)
    field_simp
    ring_nf
    exact le_rfl
  have hpos : 0 < t/(1+t) := by positivity
  change (1-exp (-t))⁻¹ ≤ _
  refine (inv_anti₀ hpos hl).trans ?_
  rw [inv_div]
  have he : (1+t)/t = 1+2*M/c := by unfold t; field_simp; ring
  rw [he,show (1+2/c)*M = M+2*M/c by ring]
  exact add_le_add hM le_rfl

namespace Rectangle
variable (B : Rectangle r d)

def scaledOccupation (α : Atom r d) (i : Fin (r+2)) : ℝ :=
  (α.val i.succ:ℝ)/B.width i

def moment (S : Finset (Atom r d)) (u : ℝ) (v : Fin (r+3) → ℝ) (k : Fin (r+2) → ℕ) : ℝ :=
  ∑ α ∈ S, atomRadius u v α * ∏ i, B.scaledOccupation α i ^ k i

/-- The upper half of the logarithmic coordinate bounds used for moments. -/
structure UpperRadii (u : ℝ) (v : Fin (r+3) → ℝ) (e : Fin (r+2) → ℝ) (c U : ℝ) : Prop where
  gauge : v 0 = 0
  count : u ≤ 0
  decay : 0 < c
  multiple : 0 ≤ U
  odds : ∀ i, 0 ≤ e i
  spatial : ∀ i, v i.succ ≤ -(c/(B.width i:ℝ))
  sparse : ∀ i, exp (v i.succ) ≤ U*e i

theorem moment_le {S : Finset (Atom r d)} {u c U : ℝ} {v : Fin (r+3) → ℝ}
    {e : Fin (r+2) → ℝ} (h : B.UpperRadii u v e c U) (k : Fin (r+2) → ℕ) :
    B.moment S u v k ≤
      ((∏ i, momentCoefficient c U (k i))*(∏ i, occurrence (e i) (k i))) *
        ((1+2/c)^(r+2)*(∏ i, (B.width i:ℝ))) := by
  classical
  let y (i : Fin (r+2)) := exp (-(c/(2*(B.width i:ℝ))))
  let F (α : Atom r d) (i : Fin (r+2)) := α.val i.succ
  let M := (∏ i, momentCoefficient c U (k i))*(∏ i, occurrence (e i) (k i))
  have hM : 0 ≤ M := mul_nonneg
    (prod_nonneg fun _ _ => momentCoefficient_nonneg h.multiple c _ h.decay)
    (prod_nonneg fun i _ => occurrence_nonneg (h.odds i) _)
  have hy (i : Fin (r+2)) : 0 < y i := exp_pos _
  have hy1 (i : Fin (r+2)) : y i < 1 := by
    have hw : (0:ℝ) < B.width i := Nat.cast_pos.mpr (B.width_pos i)
    exact exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos h.decay (by positivity)))
  have hp (α : Atom r d) :
      atomRadius u v α * ∏ i, B.scaledOccupation α i ^ k i ≤ M*(∏ i, y i ^ F α i) := by
    have hrow (i : Fin (r+2)) :
        B.scaledOccupation α i ^ k i * exp ((F α i:ℝ)*v i.succ) ≤
          momentCoefficient c U (k i)*occurrence (e i) (k i)*y i^F α i := by
      have hw : (1:ℝ) ≤ B.width i := by exact_mod_cast Nat.succ_le_of_lt (B.width_pos i)
      have hh := row_moment_le hw h.decay h.multiple (h.odds i) (h.spatial i) (h.sparse i)
        (F α i) (k i)
      rw [show exp (-(c/(2*(B.width i:ℝ)))*(F α i:ℝ)) = y i^F α i by
        unfold y
        rw [mul_comm,exp_nat_mul]] at hh
      exact hh
    unfold atomRadius
    rw [affine_of_succ α u v h.gauge,exp_add,exp_sum,mul_assoc]
    refine (mul_le_of_le_one_left ?_ (exp_le_one_iff.mpr h.count)).trans ?_
    · exact mul_nonneg (prod_nonneg fun _ _ => (exp_pos _).le)
        (prod_nonneg fun i _ => pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
    · change (∏ i, exp ((F α i:ℝ)*v i.succ)) * ∏ i, B.scaledOccupation α i ^ k i ≤ _
      rw [mul_comm,← prod_mul_distrib]
      refine (prod_le_prod₀ (fun i _ => mul_nonneg (pow_nonneg
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _) (exp_pos _).le)
        (fun i _ => hrow i)).trans_eq ?_
      unfold M
      rw [prod_mul_distrib,prod_mul_distrib]
  have hsum : ∑ α ∈ S, ∏ i, y i ^ F α i ≤ ∏ i, (1-y i)⁻¹ := by
    refine (Spatial.box_sum S (fun i n => y i^n)
      (fun i _ => pow_nonneg (hy i).le _)).trans ?_
    apply prod_le_prod₀ (fun i _ => sum_nonneg fun n _ => pow_nonneg (hy i).le n)
    intro i _
    rw [← tsum_geometric_of_lt_one (hy i).le (hy1 i)]
    exact (summable_geometric_of_lt_one (hy i).le (hy1 i)).sum_le_tsum _ fun n _ => pow_nonneg (hy i).le n
  have hprod : ∏ i, (1-y i)⁻¹ ≤ (1+2/c)^(r+2)*(∏ i, (B.width i:ℝ)) := by
    have hpower : (1+2/c)^(r+2) = ∏ _i : Fin (r+2), (1+2/c) := by simp
    rw [hpower,← prod_mul_distrib]
    apply prod_le_prod₀ (fun i _ => inv_nonneg.mpr (sub_pos.mpr (hy1 i)).le)
    intro i _
    exact inv_geom_gap_le h.decay (by exact_mod_cast Nat.succ_le_of_lt (B.width_pos i))
  unfold moment
  exact (sum_le_sum (fun α _ => hp α)).trans (by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum.trans hprod) hM)

end Rectangle
end
end Foulkes.FixedScale.Transition.Box
