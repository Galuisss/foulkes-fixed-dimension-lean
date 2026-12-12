import Foulkes.Transition.CountMajorant
import Mathlib.Analysis.Calculus.SmoothSeries

namespace Foulkes.FixedScale.Transition

open Finset Filter Topology
open scoped BigOperators
noncomputable section

private def exponentialMoment (a : ℕ → ℂ) (c : ℕ → ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  ∑' j, a j*(c j:ℂ)^k*Complex.exp ((c j:ℂ)*w)

private theorem norm_pow_mul_exp_le {R x : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (k : ℕ) :
    x^k*Real.exp ((R/2)*x) ≤ ((k.factorial:ℝ)/(R/2)^k)*Real.exp (R*x) := by
  have h := Real.pow_div_factorial_le_exp ((R/2)*x) (mul_nonneg (half_pos hR).le hx) k
  rw [div_le_iff₀ (by positivity),mul_pow] at h
  have hp : x^k ≤ ((k.factorial:ℝ)/(R/2)^k)*Real.exp ((R/2)*x) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos (half_pos hR) k)]
    simpa only [mul_comm] using h
  refine (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add,show R/2*x+R/2*x=R*x by ring]

private theorem exponentialMoment_term_le (a : ℕ → ℂ) (c : ℕ → ℝ)
    {R : ℝ} (hR : 0 < R) (j k : ℕ) {w : ℂ} (hw : w ∈ Metric.ball 0 (R/2)) :
    ‖a j*(c j:ℂ)^k*Complex.exp ((c j:ℂ)*w)‖ ≤
      ((k.factorial:ℝ)/(R/2)^k)*(‖a j‖*Real.exp (R*|c j|)) := by
  have hw' : ‖w‖ ≤ R/2 := by exact (by simpa using hw : ‖w‖ < R/2).le
  have H : ‖Complex.exp ((c j:ℂ)*w)‖ ≤ Real.exp ((R/2)*|c j|) := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm (R/2)]
    exact mul_le_mul_of_nonneg_left hw' (abs_nonneg _)
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  calc
    _ ≤ ‖a j‖*(|c j|^k*Real.exp ((R/2)*|c j|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (by positivity)) (norm_nonneg _)
    _ ≤ ‖a j‖ * (((k.factorial:ℝ)/(R/2)^k)*Real.exp (R*|c j|)) :=
      mul_le_mul_of_nonneg_left (norm_pow_mul_exp_le hR (abs_nonneg (c j)) k) (norm_nonneg (a j))
    _ = _ := by ring

private theorem hasDerivAt_exponentialMoment (a : ℕ → ℂ) (c : ℕ → ℝ)
    {R : ℝ} (hR : 0 < R) (ha : Summable fun j => ‖a j‖*Real.exp (R*|c j|))
    (k : ℕ) (w : ℂ) (hw : w ∈ Metric.ball 0 (R/2)) :
    HasDerivAt (exponentialMoment a c k) (exponentialMoment a c (k+1) w) w := by
  let f (ℓ j : ℕ) (z : ℂ) := a j*(c j:ℂ)^ℓ*Complex.exp ((c j:ℂ)*z)
  have h0 : (0:ℂ) ∈ Metric.ball 0 (R/2) := Metric.mem_ball_self (half_pos hR)
  have hd (j : ℕ) (z : ℂ) : HasDerivAt (f k j) (f (k+1) j z) z := by
    have h := (((hasDerivAt_id z).const_mul (c j:ℂ)).cexp).const_mul (a j*(c j:ℂ)^k)
    convert h using 1
    · rfl
    · dsimp only [f,id]
      rw [pow_succ]
      ring
  exact hasDerivAt_tsum_of_isPreconnected
    (ha.mul_left ((k+1).factorial/(R/2)^(k+1))) Metric.isOpen_ball
    (convex_ball (0:ℂ) _).isPreconnected (fun j z _ => hd j z)
    (fun j _ hz => exponentialMoment_term_le a c hR j (k+1) hz) h0
    (Summable.of_norm_bounded (ha.mul_left (k.factorial/(R/2)^k))
      (fun j => exponentialMoment_term_le a c hR j k h0)) hw

private theorem iteratedDeriv_exponentialMoment (a : ℕ → ℂ) (c : ℕ → ℝ)
    {R : ℝ} (hR : 0 < R) (ha : Summable fun j => ‖a j‖*Real.exp (R*|c j|)) (k : ℕ) :
    Set.EqOn (iteratedDeriv k (exponentialMoment a c 0)) (exponentialMoment a c k)
      (Metric.ball 0 (R/2)) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using Set.eqOn_refl _ _
  | succ k ih =>
      rw [iteratedDeriv_succ]
      intro w hw
      have he := (Metric.isOpen_ball.eventually_mem hw).mono fun z hz => ih hz
      rw [Filter.EventuallyEq.deriv_eq he]
      exact (hasDerivAt_exponentialMoment a c hR ha k w hw).deriv

/-- Exponentially summable centered count moments are analytic
derivatives with respect to an additive log-count radius. -/
theorem iteratedDeriv_tsum_centered_count (a : ℕ → ℂ) (c : ℕ → ℝ)
    {R : ℝ} (hR : 0 < R) (ha : Summable fun j => ‖a j‖*Real.exp (R*|c j|)) (k : ℕ) :
    iteratedDeriv k (fun w : ℂ => ∑' j, a j*Complex.exp ((c j:ℂ)*w)) 0 =
      ∑' j, a j*(c j:ℂ)^k := by
  have h := iteratedDeriv_exponentialMoment a c hR ha k
    (Metric.mem_ball_self (half_pos hR) : (0:ℂ) ∈ Metric.ball 0 (R/2))
  have he : exponentialMoment a c 0 = fun w => ∑' j, a j*Complex.exp ((c j:ℂ)*w) := by
    funext w
    simp only [exponentialMoment,pow_zero,mul_one]
  rw [← he]
  simpa only [exponentialMoment,mul_zero,Complex.exp_zero,mul_one] using h

/-- An absolutely convergent count series and its analytic evaluation
have identical centered moments. A larger admissible count radius
provides all orders of termwise differentiation. -/
theorem iteratedDeriv_centered_evalCountSeries {r : ℕ} (u : Fin (r+2) → ℂ) (z : ℂ)
    (P : PowerSeries (CountCurve.R r)) (F : ℂ → ℂ) (s R : ℝ) (hR : 0 < R)
    (hF : ∀ w : ℂ, ‖w‖ ≤ R →
      (Summable fun j => ‖PowerSeries.coeff j (evalCountSeries u (z*Complex.exp w) P)‖) ∧
      HasSum (fun j => PowerSeries.coeff j (evalCountSeries u (z*Complex.exp w) P)) (F w))
    (k : ℕ) :
    iteratedDeriv k (fun w => Complex.exp (-(s:ℂ)*w)*F w) 0 =
      ∑' j, PowerSeries.coeff j (evalCountSeries u z P) * ((j:ℂ)-s)^k := by
  let a (j : ℕ) := PowerSeries.coeff j (evalCountSeries u z P)
  let c (j : ℕ) := (j:ℝ)-s
  have hc (j : ℕ) : (c j:ℂ) = (j:ℂ)-s := by simp [c]
  have hCoeff (w : ℂ) (j : ℕ) :
      PowerSeries.coeff j (evalCountSeries u (z*Complex.exp w) P) =
        a j * Complex.exp ((j:ℂ)*w) := by
    rw [coeff_evalCountSeries, mul_pow,← Complex.exp_nat_mul]
    unfold a
    rw [coeff_evalCountSeries]
    ring
  have hBig : ‖(R:ℂ)‖ ≤ R := by simp [abs_of_pos hR]
  have hA : Summable (fun j => ‖a j‖*Real.exp (R*(j:ℝ))) := by
    convert (hF (R:ℂ) hBig).1 using 1
    funext j
    rw [hCoeff,norm_mul,mul_comm R,Complex.norm_exp]
    simp
  have ha : Summable (fun j => ‖a j‖ * Real.exp (R * |c j|)) := by
    refine (hA.mul_left (Real.exp (R*|s|))).of_nonneg_of_le (fun _ => by positivity) ?_
    intro j
    rw [mul_left_comm,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hR.le
    simpa only [c,sub_zero,zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j),add_comm] using
      abs_sub_le (j:ℝ) 0 s
  have he : (fun w => Complex.exp (-(s:ℂ)*w)*F w) =ᶠ[𝓝 (0:ℂ)]
      (fun w => ∑' j, a j*Complex.exp ((c j:ℂ)*w)) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hR] with w hw
    have hw' : ‖w‖ ≤ R := (by simpa using hw : ‖w‖ < R).le
    symm
    apply HasSum.tsum_eq
    convert ((hF w hw').2.mul_left (Complex.exp (-(s:ℂ)*w))) using 1
    funext j
    rw [hc,hCoeff,mul_left_comm,← Complex.exp_add]
    congr 2
    ring
  rw [he.iteratedDeriv_eq k]
  simpa only [hc] using iteratedDeriv_tsum_centered_count a c hR ha k

end
end Foulkes.FixedScale.Transition
