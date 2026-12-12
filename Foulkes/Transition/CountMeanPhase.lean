import Foulkes.Transition.CountCenteredPressure
import Foulkes.Transition.CountTilt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Foulkes.FixedScale.Transition

open Finset Real
open scoped BigOperators Classical
noncomputable section

private theorem norm_phase_geometricMean_sub {q φ : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    let w := (q:ℂ)*Complex.exp (Complex.I*φ)
    ‖w/(1-w)-((q/(1-q):ℝ):ℂ)‖ ≤ q/(1-q)^2*|φ| := by
  dsimp only
  let W := Complex.exp (Complex.I*φ)
  let w := (q:ℂ)*W
  have hW : ‖W‖ = 1 := by
    change ‖Complex.exp (Complex.I*φ)‖ = 1
    rw [Complex.norm_exp]
    simp
  have hw : ‖w‖ = q := by
    rw [show w=(q:ℂ)*W from rfl,norm_mul,hW,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq]
  have hd : 1-q ≤ ‖1-w‖ := by simpa only [norm_one,hw] using norm_sub_norm_le (1:ℂ) w
  have hne : 1-w ≠ 0 := by
    intro he
    have hp := (sub_pos.mpr hq').trans_le hd
    rw [he,norm_zero] at hp
    exact lt_irrefl 0 hp
  have hqne : 1-(q:ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hq').ne'
  change ‖w/(1-w)-((q/(1-q):ℝ):ℂ)‖ ≤ _
  have he : ‖w-(q:ℂ)‖ ≤ q*|φ| := by
    rw [show w-(q:ℂ)=(q:ℂ)*(W-1) by rw [show w=(q:ℂ)*W from rfl]; ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=φ)) hq
  rw [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,
    show w/(1-w)-(q:ℂ)/(1-q) = (w-q)/((1-w)*(1-q)) by field_simp [hne,hqne]; ring,
    norm_div,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hq')]
  rw [div_mul_eq_mul_div,pow_two]
  exact div_le_div₀ (by positivity) he (mul_pos (sub_pos.mpr hq') (sub_pos.mpr hq'))
    (mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hq'.le))

theorem positiveWeight_phase {r d : ℕ} (u φ : Fin (r+2) → ℝ) (i : PositiveAlphabet r d) :
    positiveWeight (fun k => (u k:ℂ)*Complex.exp (Complex.I*φ k)) i =
      (positiveWeight u i:ℝ)*Complex.exp (Complex.I * ((∑ k, (i.val.2.val k:ℝ)*φ k):ℝ)) := by
  unfold positiveWeight
  simp only [mul_pow,prod_mul_distrib,← Complex.exp_nat_mul,Complex.ofReal_prod,
    Complex.ofReal_pow,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,mul_sum,Complex.exp_sum]
  congr 1
  apply prod_congr rfl
  intro k _
  congr 1
  ring

/-- Spatial phases perturb the complex counting mean by the sum of
their coordinatewise first moments, weighted by the geometric variance. -/
theorem norm_complexPositiveCountMean_sub_real_le {r d : ℕ} (u φ : Fin (r+2) → ℝ)
    (hu : ∀ i, 0 ≤ u i) (ξ : ℝ)
    (h : ∀ i : PositiveAlphabet r d, exp ξ*positiveWeight u i < 1) :
    ‖complexPositiveCountMean d (fun k => (u k:ℂ)*Complex.exp (Complex.I*φ k)) (exp ξ:ℂ) -
      (positiveCountMean d u ξ:ℂ)‖ ≤
      ∑ i : PositiveAlphabet r d, ((exp ξ*positiveWeight u i)/(1-exp ξ*positiveWeight u i)^2) *
        ∑ k, (i.val.2.val k:ℝ)*|φ k| := by
  simp only [complexPositiveCountMean,positiveCountMean,Complex.ofReal_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  let q := exp ξ*positiveWeight u i
  let θ := ∑ k, (i.val.2.val k:ℝ)*φ k
  have hq : 0 ≤ q := mul_nonneg (exp_pos _).le (prod_nonneg fun k _ => pow_nonneg (hu k) _)
  have he := norm_phase_geometricMean_sub (φ:=θ) hq (h i)
  have hph : |θ| ≤ ∑ k, (i.val.2.val k:ℝ)*|φ k| := by
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
  have hEval : (exp ξ:ℂ) *
      positiveWeight (fun k => (u k:ℂ)*Complex.exp (Complex.I*φ k)) i = (q:ℂ)*Complex.exp (Complex.I*θ) := by
    rw [positiveWeight_phase,mul_assoc (exp ξ:ℂ) _ _ |>.symm,← Complex.ofReal_mul]
  rw [hEval]
  exact he.trans (mul_le_mul_of_nonneg_left hph (by positivity))

end
end Foulkes.FixedScale.Transition
