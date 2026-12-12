import Foulkes.Transition.ComplexCount
import Foulkes.Transition.CountMoments

namespace Foulkes.FixedScale.Transition

open Finset Real Filter Topology
open scoped BigOperators Classical
noncomputable section

private theorem real_geometric_moment_bound (k : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    Summable (fun n : ℕ => ((n:ℝ)+1)^k*t^(n+1)) ∧
      (∑' n : ℕ, ((n:ℝ)+1)^k*t^(n+1)) ≤ (k.factorial:ℝ)*t/(1-t)^(k+1) := by
  have hbin := (hasSum_choose_mul_geometric_of_norm_lt_one k (r:=t)
    (by simpa only [Real.norm_eq_abs,abs_of_nonneg ht] using ht')).mul_left ((k.factorial:ℝ)*t)
  have hcomp (n : ℕ) : ((n:ℝ)+1)^k*t^(n+1) ≤
      ((k.factorial:ℝ)*t)*((Nat.choose (n+k) k:ℝ)*t^n) := by
    have hh : ((n:ℝ)+1)^k ≤ (k.factorial:ℝ)*Nat.choose (n+k) k := by
      exact_mod_cast (Nat.pow_succ_le_ascFactorial (n+1) k).trans_eq (Nat.ascFactorial_eq_factorial_mul_choose n k)
    rw [pow_succ' t]
    exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by ring)
  have hS := hbin.summable.of_nonneg_of_le (fun n => by positivity) hcomp
  exact ⟨hS,(hS.tsum_le_tsum hcomp hbin.summable).trans_eq (by rw [hbin.tsum_eq]; ring)⟩

/-- A positive-color Euler log cumulant has an absolutely convergent
count expansion with a bound linear in the total atomic mass. -/
theorem countCumulant_norm_tsum_le {r d : ℕ} (u : Fin (r+2) → ℂ) (z : ℂ)
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hconv : ∀ i : PositiveAlphabet r d, ‖z*positiveWeight u i‖ ≤ 1-δ) :
    let F := ((CountCurve.centeredCountOperator (0:CountCurve.R r))^[k+1])
      (PowerSeries.logOf (CountCurve.colors r d))
    let f := fun n : ℕ => z^(n+1)*(MvPolynomial.eval₂Hom Complex.ofRealHom u) (PowerSeries.coeff (n+1) F)
    Summable (fun n => ‖f n‖) ∧
      (∑' n, ‖f n‖) ≤ k.factorial/δ^(k+1) * ∑ i : PositiveAlphabet r d, ‖z*positiveWeight u i‖ := by
  dsimp only
  let p (i : PositiveAlphabet r d) := z*positiveWeight u i
  let g (i : PositiveAlphabet r d) (n : ℕ) := ((n:ℝ)+1)^k*‖p i‖^(n+1)
  have hg i := real_geometric_moment_bound k (norm_nonneg (p i)) ((hconv i).trans_lt (by linarith))
  have hsum := summable_sum (s:=univ) (fun i _ => (hg i).1)
  have hbound (n : ℕ) :
      ‖z^(n+1)*(MvPolynomial.eval₂Hom Complex.ofRealHom u)
        (PowerSeries.coeff (n+1) (((CountCurve.centeredCountOperator (0:CountCurve.R r))^[k+1])
          (PowerSeries.logOf (CountCurve.colors r d))))‖ ≤ ∑ i, g i n := by
    rw [CountCurve.coeff_iterate_centeredCountOperator,map_mul,sub_zero,map_pow,map_natCast,
      coeff_logOf_colors_eval,mul_sum,mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    have hn : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
    rw [show z^(n+1)*(((n+1:ℕ):ℂ)^(k+1)*(positiveWeight u i^(n+1)/(n+1))) =
        ((n:ℂ)+1)^k*(p i)^(n+1) by
      simp only [p,mul_pow,Nat.cast_succ,pow_succ ((n:ℂ)+1)]
      field_simp [hn]]
    simp only [g,norm_mul,norm_pow,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
      Complex.norm_real]
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
  have hs := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  refine ⟨hs,(hs.tsum_le_tsum hbound hsum).trans ?_⟩
  have hG : HasSum (fun n => ∑ i, g i n) (∑ i, ∑' n, g i n) :=
    hasSum_sum (s:=univ) (fun i _ => (hg i).1.hasSum)
  rw [hG.tsum_eq,mul_sum]
  apply sum_le_sum
  intro i _
  have hi := (hg i).2
  change (∑' n, g i n) ≤ _
  refine hi.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hδ _)
    (pow_le_pow_left₀ hδ.le (by linarith only [hconv i]) _)

end
end Foulkes.FixedScale.Transition
