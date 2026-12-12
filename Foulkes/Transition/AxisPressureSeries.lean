import Foulkes.Transition.CurveInsertion
import Foulkes.Transition.AxisFourier
import Foulkes.Transition.AxisLogEvaluation

namespace Foulkes.FixedScale.CountCurve

open Finset Polynomial
open scoped Classical BigOperators
noncomputable section

private theorem map_logOf_normalized {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (f : A →+* B) (P : PowerSeries A) (hP : P.constantCoeff = 1) :
    (PowerSeries.logOf P).map f = PowerSeries.logOf (P.map f) := by
  have h₀ : (P-1).constantCoeff = 0 := by simp [hP]
  rw [PowerSeries.logOf_eq,PowerSeries.logOf_eq]
  simp only [PowerSeries.map]
  have he := PowerSeries.map_log f
  change (MvPowerSeries.map f) (PowerSeries.log A) = PowerSeries.log B at he
  rw [PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' h₀)]
  erw [he,map_sub,map_one]

private theorem map_normalizedBinomial {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] [Algebra ℝ A] [Algebra ℝ B] (f : A →ₐ[ℝ] B)
    (P : PowerSeries A) (hP : P.constantCoeff = 1) (t : ℝ) :
    ((PowerSeries.binomialSeries ℝ t).subst (P-1)).map f.toRingHom =
      (PowerSeries.binomialSeries ℝ t).subst (P.map f.toRingHom-1) := by
  have hP' : (P.map f.toRingHom).constantCoeff=1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,hP,map_one]
  rw [Transition.normalizedBinomial_eq_exp P hP,Transition.normalizedBinomial_eq_exp _ hP']
  have hh : (PowerSeries.C (algebraMap ℝ A t)*PowerSeries.logOf P).constantCoeff = 0 := by
    simp [PowerSeries.constantCoeff_logOf hP]
  rw [PowerSeries.map_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hh),
    PowerSeries.map_exp,map_mul,PowerSeries.C,MvPowerSeries.map_C]
  have he : f.toRingHom (algebraMap ℝ A t) = algebraMap ℝ B t := f.commutes t
  rw [he]
  change (PowerSeries.exp B).subst
    (PowerSeries.C (algebraMap ℝ B t) * (PowerSeries.logOf P).map f.toRingHom) = _
  have H := map_logOf_normalized f.toRingHom P hP
  simp only [PowerSeries.map] at H ⊢
  rw [H]

private theorem realAxisPolynomialSeries_map (d n : ℕ) :
    ((realAxisPolynomial d n : ℝ[X]) : PowerSeries ℝ).map Complex.ofRealHom =
      Transition.axisPolynomialSeries d n := by
  apply PowerSeries.ext
  intro i
  simp [realAxisPolynomial,Transition.axisPolynomialSeries,PowerSeries.coeff_map,Polynomial.coeff_coe]

/-- Summing the mixed axis series on any admissible complex spatial
radius gives the weighted exponential of its two Gaussian-binomial logs. -/
theorem axisMixSeries_eval_hasSum {r : ℕ} (x : Configuration r) (j : ℕ) (t : ℝ)
    (q : ℂ) (hq : ‖q‖ < 1) :
    let L₀ := (∑ i ∈ range x.a, Complex.log (1-q^(x.b-j+i+1))) -
      ∑ i ∈ range x.a, Complex.log (1-q^(i+1))
    let L₁ := (∑ i ∈ range x.b, Complex.log (1-q^(x.a-j+i+1))) -
      ∑ i ∈ range x.b, Complex.log (1-q^(i+1))
    Summable (fun k => ‖q^k*((PowerSeries.coeff (R:=ℝ) k (axisMixSeries x j t)):ℂ)‖) ∧
    HasSum (fun k => q^k*((PowerSeries.coeff (R:=ℝ) k (axisMixSeries x j t)):ℂ))
      (Complex.exp ((1-t)*L₀+t*L₁)) := by
  dsimp only
  let f := Complex.ofRealHom
  let R₀ := Transition.axisPolynomialSeries x.a (x.b-j)
  let R₁ := Transition.axisPolynomialSeries x.b (x.a-j)
  let P := (PowerSeries.binomialSeries ℝ (1-t)).subst (R₀-1)
  let Q := (PowerSeries.binomialSeries ℝ t).subst (R₁-1)
  have hmap : (axisMixSeries x j t).map f = P*Q := by
    rw [axisMixSeries,map_mul]
    change (PowerSeries.map (Algebra.ofId ℝ ℂ).toRingHom) ((PowerSeries.binomialSeries ℝ (1-t)).subst
        ((realAxisPolynomial x.a (x.b-j):PowerSeries ℝ)-1)) *
      (PowerSeries.map (Algebra.ofId ℝ ℂ).toRingHom) ((PowerSeries.binomialSeries ℝ t).subst
        ((realAxisPolynomial x.b (x.a-j):PowerSeries ℝ)-1)) = _
    erw [map_normalizedBinomial _ _ (realAxisPolynomial_constant x.a (x.b-j)),
      map_normalizedBinomial _ _ (realAxisPolynomial_constant x.b (x.a-j))]
    change (PowerSeries.binomialSeries ℝ (1-t)).subst
        (((realAxisPolynomial x.a (x.b-j):PowerSeries ℝ).map Complex.ofRealHom)-1) *
      (PowerSeries.binomialSeries ℝ t).subst (((realAxisPolynomial x.b (x.a-j):PowerSeries ℝ).map
        Complex.ofRealHom)-1) = _
    rw [realAxisPolynomialSeries_map,realAxisPolynomialSeries_map]
  have he (k : ℕ) : q^k*((PowerSeries.coeff (R:=ℝ) k (axisMixSeries x j t)):ℂ) =
      PowerSeries.coeff k (PowerSeries.rescale q P * PowerSeries.rescale q Q) := by
    rw [← map_mul,PowerSeries.coeff_rescale,← hmap,PowerSeries.coeff_map]
    rfl
  have h₀ := Transition.eval_axisPolynomial_fractional_hasSum q hq x.a (x.b-j) (1-t)
  have h₁ := Transition.eval_axisPolynomial_fractional_hasSum q hq x.b (x.a-j) t
  have hP : Summable fun k => ‖PowerSeries.coeff k (PowerSeries.rescale q P)‖ := by
    simp only [PowerSeries.coeff_rescale]
    exact h₀.1
  have hQ : Summable fun k => ‖PowerSeries.coeff k (PowerSeries.rescale q Q)‖ := by
    simp only [PowerSeries.coeff_rescale]
    exact h₁.1
  have hS := summable_norm_coeff_mul hP hQ
  simp_rw [he]
  refine ⟨hS,hS.of_norm.hasSum_iff.mpr ?_⟩
  rw [tsum_coeff_mul hP hQ]
  simp only [PowerSeries.coeff_rescale]
  rw [h₀.2.tsum_eq,h₁.2.tsum_eq,← Complex.exp_add]
  simp only [Complex.ofReal_sub,Complex.ofReal_one]

/-- The Gaussian-binomial logarithm on the spatial contour. -/
def axisSeriesLog (q : ℂ) (d n : ℕ) : ℂ :=
  (∑ i ∈ range d, Complex.log (1-q^(n+i+1))) - ∑ i ∈ range d, Complex.log (1-q^(i+1))

/-- The differentiated mixed axis factor sums to its analytic value times
the difference of its two logarithms. -/
theorem axisMixDerivative_eval_hasSum {r : ℕ} (x : Configuration r) (j : ℕ) (t : ℝ)
    (q : ℂ) (hq : ‖q‖ < 1) :
    let A := axisSeriesLog q x.a (x.b-j)
    let B := axisSeriesLog q x.b (x.a-j)
    Summable (fun k => ‖q^k*((PowerSeries.coeff (R:=ℝ) k (axisMixDerivative x j t)):ℂ)‖) ∧
    HasSum (fun k => q^k*((PowerSeries.coeff (R:=ℝ) k (axisMixDerivative x j t)):ℂ))
      (Complex.exp ((1-t)*A+t*B)*(B-A)) := by
  dsimp only
  let f := Complex.ofRealHom
  let P := (axisMixSeries x j t).map f
  let A := (PowerSeries.logOf ((realAxisPolynomial x.a (x.b-j):ℝ[X]): PowerSeries ℝ)).map f
  let B := (PowerSeries.logOf ((realAxisPolynomial x.b (x.a-j):ℝ[X]): PowerSeries ℝ)).map f
  have hD : (axisMixDerivative x j t).map f = P*(B-A) := by
    unfold axisMixDerivative P B A
    rw [map_mul,map_sub]
  have h₀ : A = PowerSeries.logOf (Transition.axisPolynomialSeries x.a (x.b-j)) := by
    unfold A
    rw [map_logOf_normalized _ _ (realAxisPolynomial_constant x.a (x.b-j))]
    congr 1
    exact realAxisPolynomialSeries_map x.a (x.b-j)
  have h₁ : B = PowerSeries.logOf (Transition.axisPolynomialSeries x.b (x.a-j)) := by
    unfold B
    rw [map_logOf_normalized _ _ (realAxisPolynomial_constant x.b (x.a-j))]
    congr 1
    exact realAxisPolynomialSeries_map x.b (x.a-j)
  obtain ⟨hA,hAs⟩ := Transition.eval_axisPolynomial_log_hasSum q hq x.a (x.b-j)
  obtain ⟨hB,hBs⟩ := Transition.eval_axisPolynomial_log_hasSum q hq x.b (x.a-j)
  obtain ⟨hP,hPs⟩ := axisMixSeries_eval_hasSum x j t q hq
  have hA' : Summable (fun k => ‖PowerSeries.coeff k (PowerSeries.rescale q A)‖) := by
    simpa only [h₀,PowerSeries.coeff_rescale] using hA
  have hB' : Summable (fun k => ‖PowerSeries.coeff k (PowerSeries.rescale q B)‖) := by
    simpa only [h₁,PowerSeries.coeff_rescale] using hB
  have hP' : Summable (fun k => ‖PowerSeries.coeff k (PowerSeries.rescale q P)‖) := by
    simpa only [P,f,PowerSeries.coeff_rescale,PowerSeries.coeff_map,Complex.ofRealHom_eq_coe] using hP
  have hD' : Summable (fun k => ‖PowerSeries.coeff k (PowerSeries.rescale q (B-A))‖) := by
    simp only [map_sub]
    exact (hB'.add hA').of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
  have hAs' : HasSum (fun k => PowerSeries.coeff k (PowerSeries.rescale q A)) (axisSeriesLog q x.a (x.b-j)) := by
    simpa only [h₀,PowerSeries.coeff_rescale,axisSeriesLog] using hAs
  have hBs' : HasSum (fun k => PowerSeries.coeff k (PowerSeries.rescale q B)) (axisSeriesLog q x.b (x.a-j)) := by
    simpa only [h₁,PowerSeries.coeff_rescale,axisSeriesLog] using hBs
  have hPs' : HasSum (fun k => PowerSeries.coeff k (PowerSeries.rescale q P))
      (Complex.exp ((1-t)*axisSeriesLog q x.a (x.b-j) + t*axisSeriesLog q x.b (x.a-j))) := by
    simpa only [P,f,PowerSeries.coeff_rescale,PowerSeries.coeff_map,Complex.ofRealHom_eq_coe,axisSeriesLog] using hPs
  have he (k : ℕ) : q^k*((PowerSeries.coeff (R:=ℝ) k (axisMixDerivative x j t)):ℂ) =
      PowerSeries.coeff k (PowerSeries.rescale q P*PowerSeries.rescale q (B-A)) := by
    rw [← map_mul,PowerSeries.coeff_rescale,← hD,PowerSeries.coeff_map]
    rfl
  simp_rw [he]
  have hS := summable_norm_coeff_mul hP' hD'
  refine ⟨hS,hS.of_norm.hasSum_iff.mpr ?_⟩
  have hD'' : HasSum (fun k => PowerSeries.coeff k (PowerSeries.rescale q (B-A)))
      (axisSeriesLog q x.b (x.a-j)-axisSeriesLog q x.a (x.b-j)) := by
    simpa only [map_sub] using hBs'.sub hAs'
  rw [tsum_coeff_mul hP' hD',hPs'.tsum_eq,hD''.tsum_eq]

end
end Foulkes.FixedScale.CountCurve
