import Foulkes.Transition.FormalCountExp
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Algebra.Exponential

namespace Foulkes.FixedScale.CountCurve

open Finset PowerSeries
open scoped BigOperators
noncomputable section

set_option maxHeartbeats 600000

theorem summable_norm_coeff_mul {P Q : PowerSeries ℂ}
    (hP : Summable fun j => ‖PowerSeries.coeff j P‖)
    (hQ : Summable fun j => ‖PowerSeries.coeff j Q‖) :
    Summable fun j => ‖PowerSeries.coeff j (P*Q)‖ := by
  simp_rw [PowerSeries.coeff_mul]
  exact summable_norm_sum_mul_antidiagonal_of_summable_norm
    (f:=fun j : ℕ => PowerSeries.coeff j P) (g:=fun j : ℕ => PowerSeries.coeff j Q) hP hQ

theorem tsum_coeff_mul {P Q : PowerSeries ℂ} (hP : Summable fun j => ‖PowerSeries.coeff j P‖)
    (hQ : Summable fun j => ‖PowerSeries.coeff j Q‖) :
    (∑' j, PowerSeries.coeff j (P*Q)) =
      (∑' j, PowerSeries.coeff j P)*(∑' j, PowerSeries.coeff j Q) := by
  simp_rw [PowerSeries.coeff_mul]
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP hQ).symm

private theorem tsum_norm_coeff_mul_le {P Q : PowerSeries ℂ}
    (hP : Summable fun j => ‖PowerSeries.coeff j P‖)
    (hQ : Summable fun j => ‖PowerSeries.coeff j Q‖) :
    (∑' j, ‖PowerSeries.coeff j (P*Q)‖) ≤
      (∑' j, ‖PowerSeries.coeff j P‖)*(∑' j, ‖PowerSeries.coeff j Q‖) := by
  let f (j : ℕ) := ‖PowerSeries.coeff j P‖
  let g (j : ℕ) := ‖PowerSeries.coeff j Q‖
  have hf : Summable fun j => ‖f j‖ := by simpa only [f,norm_norm] using hP
  have hg : Summable fun j => ‖g j‖ := by simpa only [g,norm_norm] using hQ
  change _ ≤ (∑' j, f j)*(∑' j, g j)
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f:=f) (g:=g) hf hg]
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm (f:=f) (g:=g) hf hg).of_norm
  refine (summable_norm_coeff_mul hP hQ).tsum_le_tsum ?_ hs
  intro j
  rw [PowerSeries.coeff_mul]
  simpa only [f,g,norm_mul] using
    norm_sum_le (HasAntidiagonal.antidiagonal j)
      (fun ij => PowerSeries.coeff ij.1 P * PowerSeries.coeff ij.2 Q)

private theorem summable_norm_coeff_one :
    Summable fun j => ‖PowerSeries.coeff j (1:PowerSeries ℂ)‖ := by
  apply (summable_nat_add_iff 1).mp
  simp [PowerSeries.coeff_one]

private theorem summable_norm_coeff_pow {P : PowerSeries ℂ}
    (hP : Summable fun j => ‖PowerSeries.coeff j P‖) (k : ℕ) :
    Summable fun j => ‖PowerSeries.coeff j (P^k)‖ := by
  induction k with
  | zero => simpa only [pow_zero] using summable_norm_coeff_one
  | succ k ih =>
      rw [pow_succ]
      exact summable_norm_coeff_mul ih hP

private theorem tsum_norm_coeff_pow_le {P : PowerSeries ℂ}
    (hP : Summable fun j => ‖PowerSeries.coeff j P‖) (k : ℕ) :
    (∑' j, ‖PowerSeries.coeff j (P^k)‖) ≤ (∑' j, ‖PowerSeries.coeff j P‖)^k := by
  induction k with
  | zero => simp [PowerSeries.coeff_one,apply_ite (norm : ℂ → ℝ)]
  | succ k ih =>
      rw [pow_succ,pow_succ]
      exact (tsum_norm_coeff_mul_le (summable_norm_coeff_pow hP k) hP).trans
        (mul_le_mul_of_nonneg_right ih (tsum_nonneg fun _ => norm_nonneg _))

private theorem tsum_coeff_pow {P : PowerSeries ℂ}
    (hP : Summable fun j => ‖PowerSeries.coeff j P‖) (k : ℕ) :
    (∑' j, PowerSeries.coeff j (P^k)) = (∑' j, PowerSeries.coeff j P)^k := by
  induction k with
  | zero => simp [PowerSeries.coeff_one]
  | succ k ih => rw [pow_succ,pow_succ,tsum_coeff_mul (summable_norm_coeff_pow hP k) hP,ih]

/-- The formal exponential of an absolutely summable normalized
series evaluates to the complex exponential of its coefficient sum. -/
theorem summable_norm_and_hasSum_coeff_formal_exp (P : PowerSeries ℂ) (h0 : P.constantCoeff = 0)
    (hP : Summable fun j => ‖PowerSeries.coeff j P‖) :
    Summable (fun j => ‖PowerSeries.coeff j ((PowerSeries.exp ℂ).subst P)‖) ∧
    HasSum (fun j => PowerSeries.coeff j ((PowerSeries.exp ℂ).subst P))
      (Complex.exp (∑' j, PowerSeries.coeff j P)) := by
  let B := ∑' j, ‖PowerSeries.coeff j P‖
  let g (k j : ℕ) := PowerSeries.coeff j (P^k)/(k.factorial:ℂ)
  have gnorm (k j : ℕ) : ‖g k j‖ = ‖PowerSeries.coeff j (P^k)‖/k.factorial := by
    simp [g]
  have h₀ (k : ℕ) : Summable fun j => ‖g k j‖ := by
    simp_rw [gnorm]
    exact (summable_norm_coeff_pow hP k).div_const _
  have h₁ (k : ℕ) : (∑' j, ‖g k j‖) ≤ B^k/k.factorial := by
    simp_rw [gnorm,tsum_div_const]
    exact div_le_div_of_nonneg_right (tsum_norm_coeff_pow_le hP k) (by positivity)
  have hG : Summable (Function.uncurry fun k j => ‖g k j‖) := by
    apply (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr
    refine ⟨h₀,?_⟩
    exact (NormedSpace.expSeries_div_hasSum_exp B).summable.of_nonneg_of_le
      (fun _ => tsum_nonneg (fun _ => norm_nonneg _)) h₁
  have hcoeff j :
      PowerSeries.coeff j ((PowerSeries.exp ℂ).subst P) = ∑' k, g k j := by
    have hs := PowerSeries.HasSubst.of_constantCoeff_zero' h0
    rw [PowerSeries.coeff_subst' hs,
      ← tsum_eq_finsum (L:=SummationFilter.unconditional ℕ) (PowerSeries.coeff_subst_finite' hs _ j)]
    apply tsum_congr
    intro k
    simp [g,PowerSeries.coeff_exp,div_eq_mul_inv,mul_comm]
  have hG' : Summable (Function.uncurry g) := hG.of_norm
  have hGswap : Summable (fun p : ℕ × ℕ => ‖g p.2 p.1‖) := hG.prod_symm
  have hs : Summable (fun j => ∑' k, g k j) := hG'.prod_symm.prod
  have hterm (k : ℕ) :
      (∑' j, g k j) = (∑' j, PowerSeries.coeff j P)^k/k.factorial := by
    dsimp only [g]
    rw [tsum_div_const,tsum_coeff_pow hP]
  simp_rw [hcoeff]
  refine ⟨hGswap.prod.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j =>
    norm_tsum_le_tsum_norm (hGswap.prod_factor j)),?_⟩
  apply hs.hasSum_iff.mpr
  rw [hG'.tsum_comm,Complex.exp_eq_exp_ℂ]
  simp_rw [hterm]
  exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq

end
end Foulkes.FixedScale.CountCurve
