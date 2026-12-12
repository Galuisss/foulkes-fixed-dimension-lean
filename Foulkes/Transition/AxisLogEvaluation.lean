import Foulkes.Transition.AxisPolynomial
import Foulkes.Transition.ColoredCountEvaluation

namespace Foulkes.FixedScale.Transition

open Finset PowerSeries
open scoped BigOperators Classical Polynomial
noncomputable section

private theorem logOf_one_sub_X_pow (m : ℕ) (n : ℕ) (hm : m ≠ 0) :
    PowerSeries.coeff n (PowerSeries.logOf (1-(PowerSeries.X:PowerSeries ℂ)^m)) =
      if m ∣ n then (-1:ℂ)^(n/m)*PowerSeries.coeff (n/m) (PowerSeries.log ℂ) else 0 := by
  have h₀ : PowerSeries.HasSubst ((-1:ℂ) • (PowerSeries.X:PowerSeries ℂ)) :=
    PowerSeries.HasSubst.smul_X' (-1:ℂ)
  have h₁ : PowerSeries.HasSubst ((PowerSeries.X:PowerSeries ℂ)^m) := PowerSeries.HasSubst.X_pow hm
  have he : PowerSeries.subst ((PowerSeries.X:PowerSeries ℂ)^m)
      (PowerSeries.subst ((-1:ℂ) • (PowerSeries.X:PowerSeries ℂ)) (PowerSeries.log ℂ)) =
      (PowerSeries.log ℂ).subst (1-(PowerSeries.X:PowerSeries ℂ)^m-1) := by
    rw [PowerSeries.subst_comp_subst_apply h₀ h₁,PowerSeries.subst_smul h₁,PowerSeries.subst_X h₁]
    congr 1
    rw [neg_smul,one_smul]
    ring
  rw [PowerSeries.logOf_eq,← he,← PowerSeries.rescale_eq_subst,PowerSeries.coeff_subst_X_pow hm]
  simp only [Algebra.algebraMap_self,RingHom.id_apply,PowerSeries.coeff_rescale]

/-- An elementary axis logarithm sums to the corresponding complex
logarithm everywhere in the open spatial unit disk. -/
theorem eval_axisLogFactor_hasSum (q : ℂ) (hq : ‖q‖ < 1) {m : ℕ} (hm : m ≠ 0) :
    let f (n : ℕ) := q^n*PowerSeries.coeff n
      (PowerSeries.logOf (1-(PowerSeries.X:PowerSeries ℂ)^m))
    Summable (fun n => ‖f n‖) ∧ HasSum f (Complex.log (1-q^m)) := by
  let f (n : ℕ) := q^n*PowerSeries.coeff n
    (PowerSeries.logOf (1-(PowerSeries.X:PowerSeries ℂ)^m))
  let e (n : ℕ) := m*n
  have he : Function.Injective e := fun _ _ h => Nat.eq_of_mul_eq_mul_left hm.pos h
  have hout (j : ℕ) (hj : j ∉ Set.range e) : f j = 0 := by
    unfold f
    rw [logOf_one_sub_X_pow m j hm,ite_eq_right (fun ⟨n,h⟩ => hj ⟨n,h.symm⟩),mul_zero]
  have hq' : ‖-(q^m)‖ < 1 := by
    rw [norm_neg,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hm
  have hf (n : ℕ) : f (e n) = (-1:ℂ)^(n+1)*(-(q^m))^n/n := by
    have hd : m ∣ m*n := dvd_mul_right _ _
    unfold f e
    rw [logOf_one_sub_X_pow m _ hm,ite_eq_left hd,Nat.mul_div_cancel_left _ hm.pos,pow_mul,
      PowerSeries.coeff_log]
    by_cases hn : n=0
    · simp [hn]
    · rw [ite_eq_right hn,neg_pow]
      push_cast
      ring
  constructor
  · apply (he.summable_iff (fun j hj => by
      change ‖f j‖ = 0
      rw [hout j hj,norm_zero])).mp
    change Summable fun n => ‖f (e n)‖
    simp_rw [hf]
    refine (summable_geometric_of_lt_one (norm_nonneg _) hq').of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => ?_)
    simp only [norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast]
    cases n with
    | zero => simp
    | succ n =>
      apply div_le_self (by positivity)
      exact_mod_cast (Nat.succ_pos n)
  · apply (he.hasSum_iff hout).mp
    simp only [Function.comp_def,hf,sub_eq_add_neg]
    exact Complex.hasSum_taylorSeries_log hq'

/-- The axis Gaussian-binomial polynomial considered as a normalized
power series in the spatial letter. -/
def axisPolynomialSeries (d n : ℕ) : PowerSeries ℂ :=
  ((axisPolynomial d n).map (Int.castRingHom ℂ) : ℂ[X])

@[simp] theorem axisPolynomialSeries_constantCoeff (d n : ℕ) :
    (axisPolynomialSeries d n).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  unfold axisPolynomialSeries
  have h : (axisPolynomial d n).coeff 0 = 1 := by
    simpa only [Polynomial.coeff_zero_eq_eval_zero] using axisPolynomial_eval_zero d n
  rw [Polynomial.coeff_coe,Polynomial.coeff_map,h,map_one]

private theorem constCoeff_one_sub_axisPower {m : ℕ} (hm : m ≠ 0) :
    (1-(PowerSeries.X:PowerSeries ℂ)^m).constantCoeff = 1 := by
  simp [zero_pow hm]

private theorem axisPolynomial_log_formula (d n : ℕ) :
    PowerSeries.logOf (axisPolynomialSeries d n) =
      (∑ i ∈ range d, PowerSeries.logOf (1-(PowerSeries.X:PowerSeries ℂ)^(n+i+1))) -
      (∑ i ∈ range d, PowerSeries.logOf (1-(PowerSeries.X:PowerSeries ℂ)^(i+1))) := by
  let f : ℤ[X] →+* PowerSeries ℂ := Polynomial.coeToPowerSeries.ringHom.comp
    (Polynomial.mapRingHom (Int.castRingHom ℂ))
  have hF (e : ℕ) : f (axisFactors d e) = ∏ i ∈ range d, (1-(PowerSeries.X:PowerSeries ℂ)^(e+i+1)) := by
    unfold axisFactors f
    simp
  have h := congrArg f (axisPolynomial_mul_factors d n)
  change f (axisPolynomial d n * axisFactors d 0) = f (axisFactors d n) at h
  rw [map_mul,hF,hF] at h
  simp only [Nat.zero_add] at h
  change axisPolynomialSeries d n * (∏ i ∈ range d, (1-(PowerSeries.X:PowerSeries ℂ)^(i+1))) =
      ∏ i ∈ range d, (1-(PowerSeries.X:PowerSeries ℂ)^(n+i+1)) at h
  have hs := congrArg PowerSeries.logOf h
  have h0 (e : ℕ) : (∏ i ∈ range d, (1-(PowerSeries.X:PowerSeries ℂ)^(e+i+1))).constantCoeff = 1 := by
    rw [map_prod]
    exact prod_eq_one fun i _ => constCoeff_one_sub_axisPower (Nat.succ_ne_zero _)
  have hlog (e : ℕ) : PowerSeries.logOf (∏ i ∈ range d, (1-(PowerSeries.X:PowerSeries ℂ)^(e+i+1))) =
      ∑ i ∈ range d, PowerSeries.logOf (1-(PowerSeries.X:PowerSeries ℂ)^(e+i+1)) :=
    CountCurve.logOf_prod_normalized _ _ (fun i _ => constCoeff_one_sub_axisPower (Nat.succ_ne_zero _))
  rw [CountCurve.logOf_mul_normalized _ _ (axisPolynomialSeries_constantCoeff d n)
    (by simpa only [Nat.zero_add] using h0 0), hlog n] at hs
  rw [← show (∏ i ∈ range d, (1-(PowerSeries.X:PowerSeries ℂ)^(0+i+1))) =
      (∏ i ∈ range d, (1-(PowerSeries.X:PowerSeries ℂ)^(i+1))) by simp] at hs
  rw [hlog 0] at hs
  simpa only [Nat.zero_add] using eq_sub_of_add_eq hs

/-- The formal logarithm of the exact axis coefficient evaluates on the
spatial contour to the finite Gaussian-binomial logarithm. -/
theorem eval_axisPolynomial_log_hasSum (q : ℂ) (hq : ‖q‖ < 1) (d n : ℕ) :
    let F := PowerSeries.logOf (axisPolynomialSeries d n)
    Summable (fun j => ‖q^j*PowerSeries.coeff j F‖) ∧
    HasSum (fun j => q^j*PowerSeries.coeff j F)
      ((∑ i ∈ range d, Complex.log (1-q^(n+i+1))) -
        (∑ i ∈ range d, Complex.log (1-q^(i+1)))) := by
  dsimp only
  rw [axisPolynomial_log_formula]
  simp_rw [map_sub,map_sum,mul_sub,mul_sum]
  constructor
  · have hS (e : ℕ) := summable_sum (s:=range d)
      (fun i _ => (eval_axisLogFactor_hasSum q hq (Nat.succ_ne_zero (e+i))).1)
    refine ((hS n).add (by simpa only [Nat.zero_add] using hS 0)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun j => ?_)
    exact (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
  · have hS (e : ℕ) := hasSum_sum (s:=range d)
      (fun i _ => (eval_axisLogFactor_hasSum q hq (Nat.succ_ne_zero (e+i))).2)
    exact (hS n).sub (by simpa only [Nat.zero_add] using hS 0)

/-- The fractional axis factor has an absolutely summable spatial
expansion equal to the exponential of the axis logarithm. -/
theorem eval_axisPolynomial_fractional_hasSum (q : ℂ) (hq : ‖q‖ < 1) (d n : ℕ) (t : ℝ) :
    let P := axisPolynomialSeries d n
    let F := (PowerSeries.binomialSeries ℝ t).subst (P-1)
    Summable (fun j => ‖q^j*PowerSeries.coeff j F‖) ∧
    HasSum (fun j => q^j*PowerSeries.coeff j F)
      (Complex.exp (t*((∑ i ∈ range d, Complex.log (1-q^(n+i+1))) -
        (∑ i ∈ range d, Complex.log (1-q^(i+1)))))) := by
  dsimp only
  let P := axisPolynomialSeries d n
  have hP : P.constantCoeff = 1 := axisPolynomialSeries_constantCoeff d n
  let L := PowerSeries.C (t:ℂ)*PowerSeries.logOf P
  have hL₀ : L.constantCoeff = 0 := by simp [L,PowerSeries.constantCoeff_logOf hP]
  have hL := PowerSeries.HasSubst.of_constantCoeff_zero' hL₀
  have hQ : PowerSeries.HasSubst (q • (PowerSeries.X:PowerSeries ℂ)) :=
    PowerSeries.HasSubst.smul_X' q
  rw [normalizedBinomial_eq_exp P hP]
  change Summable (fun j => ‖q^j*PowerSeries.coeff j ((PowerSeries.exp ℂ).subst L)‖) ∧
    HasSum (fun j => q^j*PowerSeries.coeff j ((PowerSeries.exp ℂ).subst L)) _
  simp only [← PowerSeries.coeff_rescale]
  have hE : PowerSeries.rescale q ((PowerSeries.exp ℂ).subst L) =
      (PowerSeries.exp ℂ).subst (PowerSeries.rescale q L) := by
    rw [PowerSeries.rescale_eq_subst,PowerSeries.subst_comp_subst_apply hL hQ,← PowerSeries.rescale_eq_subst]
  rw [hE]
  have h0 : (PowerSeries.rescale q L).constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,hL₀,mul_zero]
  obtain ⟨hA,hB⟩ := eval_axisPolynomial_log_hasSum q hq d n
  have hMul (j : ℕ) : PowerSeries.coeff j (PowerSeries.rescale q L) =
      (t:ℂ)*(q^j*PowerSeries.coeff j (PowerSeries.logOf P)) := by
    rw [PowerSeries.coeff_rescale]
    unfold L
    rw [PowerSeries.coeff_C_mul,mul_left_comm]
  have hS : Summable fun j => ‖PowerSeries.coeff j (PowerSeries.rescale q L)‖ := by
    simp only [hMul,norm_mul]
    simpa only [P,norm_mul] using hA.mul_left ‖(t:ℂ)‖
  have he := hB.mul_left (t:ℂ)
  have hE' : (∑' j, PowerSeries.coeff j (PowerSeries.rescale q L)) =
        (t:ℂ)*((∑ i ∈ range d, Complex.log (1-q^(n+i+1))) -
          (∑ i ∈ range d, Complex.log (1-q^(i+1)))) := by
    simp only [hMul,P]
    exact he.tsum_eq
  rw [← hE']
  exact CountCurve.summable_norm_and_hasSum_coeff_formal_exp _ h0 hS

end
end Foulkes.FixedScale.Transition
