import Foulkes.Transition.CountEvaluation
import Foulkes.Transition.ComplexCount

namespace Foulkes.FixedScale.Transition

open Finset PowerSeries
open scoped BigOperators Classical
noncomputable section

/-- Count coefficients evaluated at their spatial arguments and weighted
by the powers of their outer contour variable. -/
def evalCountSeries {r : ℕ} (u : Fin (r+2) → ℂ) (z : ℂ) :
    PowerSeries (CountCurve.R r) →+* PowerSeries ℂ :=
  (PowerSeries.rescale z).comp (PowerSeries.map (MvPolynomial.eval₂Hom Complex.ofRealHom u))

@[simp] theorem coeff_evalCountSeries {r : ℕ} (u : Fin (r+2) → ℂ) (z : ℂ)
    (P : PowerSeries (CountCurve.R r)) (j : ℕ) :
    PowerSeries.coeff j (evalCountSeries u z P) =
      z^j*(MvPolynomial.eval₂Hom Complex.ofRealHom u) (PowerSeries.coeff j P) := by
  simp [evalCountSeries,PowerSeries.coeff_map]

theorem logOf_colors_constantCoeff (r d : ℕ) : (CountCurve.colors r d).constantCoeff = 1 := by
  rw [CountCurve.colors,map_prod]
  have h (w : CountCurve.R r) : (Foulkes.Finite.weightGeom w).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,Foulkes.Finite.coeff_weightGeom,pow_zero]
  simp [h]

theorem normalizedBinomial_eq_exp {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A]
    (P : PowerSeries A) (hP : P.constantCoeff=1) (t : ℝ) :
    (PowerSeries.binomialSeries ℝ t).subst (P-1) =
      (PowerSeries.exp A).subst (PowerSeries.C (algebraMap ℝ A t)*PowerSeries.logOf P) := by
  have h₀ : (P-1).constantCoeff = 0 := by simp [hP]
  have h₁ : (PowerSeries.C t*PowerSeries.log ℝ).constantCoeff = 0 := by simp
  have h₂ : (PowerSeries.C (algebraMap ℝ A t)*PowerSeries.logOf P).constantCoeff = 0 := by
    simp [PowerSeries.constantCoeff_logOf hP]
  let S₀ := PowerSeries.HasSubst.of_constantCoeff_zero' h₀
  let S₁ := PowerSeries.HasSubst.of_constantCoeff_zero' h₁
  let S₂ := PowerSeries.HasSubst.of_constantCoeff_zero' h₂
  rw [CountCurve.binomialSeries_eq_exp_log t,PowerSeries.subst_comp_subst_apply S₁ S₀,
    PowerSeries.subst_mul S₀,log_subst_eq_logOf P hP]
  have hC : (PowerSeries.C t : PowerSeries ℝ).subst (P-1) = PowerSeries.C (algebraMap ℝ A t) := by
    rw [← PowerSeries.coe_substAlgHom S₀]
    simpa only [PowerSeries.C,PowerSeries.algebraMap_apply,MvPowerSeries.algebraMap_apply,Algebra.algebraMap_self,
      RingHom.id_apply] using (PowerSeries.substAlgHom S₀).commutes t
  rw [hC]
  conv_rhs =>
    rw [← PowerSeries.map_exp (algebraMap ℝ A),PowerSeries.map_algebraMap_eq_subst_X,
      PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.X' S₂,PowerSeries.subst_X S₂]

theorem evalCountSeries_subst_exp {r : ℕ} (u : Fin (r+2) → ℂ) (z : ℂ)
    (P : PowerSeries (CountCurve.R r)) (hP : P.constantCoeff=0) :
    evalCountSeries u z ((PowerSeries.exp (CountCurve.R r)).subst P) =
      (PowerSeries.exp ℂ).subst (evalCountSeries u z P) := by
  let f := MvPolynomial.eval₂Hom Complex.ofRealHom u
  have hp : (P.map f).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,hP,map_zero]
  have h := PowerSeries.HasSubst.of_constantCoeff_zero' hP
  have hp' := PowerSeries.HasSubst.of_constantCoeff_zero' hp
  have hz : PowerSeries.HasSubst (z • (PowerSeries.X : PowerSeries ℂ)) := PowerSeries.HasSubst.smul_X' z
  change PowerSeries.rescale z (((PowerSeries.exp (CountCurve.R r)).subst P).map f) =
    (PowerSeries.exp ℂ).subst (PowerSeries.rescale z (P.map f))
  rw [PowerSeries.map_subst h,PowerSeries.map_exp,PowerSeries.rescale_eq_subst]
  simp only [PowerSeries.map] at hp' ⊢
  rw [PowerSeries.subst_comp_subst_apply hp' hz,← PowerSeries.rescale_eq_subst]

theorem eval_logOf_colors_hasSum {r d : ℕ} (u : Fin (r+2) → ℂ) (z : ℂ)
    (hz : ∀ i : PositiveAlphabet r d, ‖z*positiveWeight u i‖ < 1) :
    Summable (fun j => ‖PowerSeries.coeff j (evalCountSeries u z (PowerSeries.logOf (CountCurve.colors r d)))‖) ∧
    HasSum (fun j => PowerSeries.coeff j (evalCountSeries u z (PowerSeries.logOf (CountCurve.colors r d))))
      (∑ i : PositiveAlphabet r d, -Complex.log (1-z*positiveWeight u i)) := by
  let P := evalCountSeries u z (PowerSeries.logOf (CountCurve.colors r d))
  have h0 : PowerSeries.coeff 0 P = 0 := by
    rw [coeff_evalCountSeries,PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_logOf (logOf_colors_constantCoeff r d)]
    simp
  constructor
  · apply (summable_nat_add_iff 1).mp
    have hG := summable_sum (s:=univ) (fun i _ =>
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) (hz i)))
    refine hG.of_nonneg_of_le (fun n => norm_nonneg _) ?_
    intro n
    rw [coeff_evalCountSeries,coeff_logOf_colors_eval,mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [mul_div_assoc',← mul_pow,norm_div,norm_pow]
    have hden : 1 ≤ ‖(n:ℂ)+1‖ := by
      norm_cast
      omega
    exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one hden).trans_eq (div_one _)
  · apply (hasSum_nat_add_iff' 1).mp
    rw [sum_range_one,h0,sub_zero]
    simpa only [coeff_evalCountSeries] using hasSum_evaluated_colorLog u z hz

/-- At every admissible count contour, the normalized fractional positive
color product sums absolutely to the exponential of its complex pressure. -/
theorem eval_fractionalColor_hasSum {r d : ℕ} (u : Fin (r+2) → ℂ) (z : ℂ) (t : ℝ)
    (hz : ∀ i : PositiveAlphabet r d, ‖z*positiveWeight u i‖ < 1) :
    let F := (PowerSeries.binomialSeries ℝ t).subst (CountCurve.colors r d-1)
    Summable (fun j => ‖PowerSeries.coeff j (evalCountSeries u z F)‖) ∧
    HasSum (fun j => PowerSeries.coeff j (evalCountSeries u z F))
      (Complex.exp (t*∑ i : PositiveAlphabet r d, -Complex.log (1-z*positiveWeight u i))) := by
  dsimp only
  rw [normalizedBinomial_eq_exp _ (logOf_colors_constantCoeff r d)]
  let L := PowerSeries.C (algebraMap ℝ (CountCurve.R r) t)*PowerSeries.logOf (CountCurve.colors r d)
  have hL : L.constantCoeff=0 := by
    simp [L,PowerSeries.constantCoeff_logOf (logOf_colors_constantCoeff r d)]
  rw [evalCountSeries_subst_exp u z L hL]
  have h₀ : (evalCountSeries u z L).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_evalCountSeries,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,hL]
    simp
  have hCt : evalCountSeries u z (PowerSeries.C (algebraMap ℝ (CountCurve.R r) t)) =
      PowerSeries.C (t:ℂ) := by
    apply PowerSeries.ext
    intro j
    rw [coeff_evalCountSeries,PowerSeries.coeff_C,PowerSeries.coeff_C]
    split_ifs with hj
    · subst j
      simp
    · simp
  have hform : evalCountSeries u z L =
      PowerSeries.C (t:ℂ)*evalCountSeries u z (PowerSeries.logOf (CountCurve.colors r d)) := by
    change evalCountSeries u z (PowerSeries.C (algebraMap ℝ (CountCurve.R r) t)*
      PowerSeries.logOf (CountCurve.colors r d)) = _
    rw [map_mul,hCt]
  obtain ⟨hS,he⟩ := eval_logOf_colors_hasSum u z hz
  have hS' : Summable fun j => ‖PowerSeries.coeff j (evalCountSeries u z L)‖ := by
    simp only [hform,PowerSeries.coeff_C_mul,norm_mul]
    exact hS.mul_left _
  have he' : (∑' j, PowerSeries.coeff j (evalCountSeries u z L)) =
      t*∑ i : PositiveAlphabet r d, -Complex.log (1-z*positiveWeight u i) := by
    simp only [hform,PowerSeries.coeff_C_mul,tsum_mul_left,he.tsum_eq]
  rw [← he']
  exact CountCurve.summable_norm_and_hasSum_coeff_formal_exp _ h₀ hS'

end
end Foulkes.FixedScale.Transition
