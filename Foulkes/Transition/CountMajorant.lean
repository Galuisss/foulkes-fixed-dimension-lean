import Foulkes.Transition.CurveIntegral

namespace Foulkes.FixedScale.Transition

open Finset Filter PowerSeries
open scoped BigOperators Classical
noncomputable section

private def dominatedBy (a b : ℂ) : Prop :=
  b.im = 0 ∧ ‖a‖ ≤ b.re

private theorem dominatedBy_mul {a₁ a₂ b₁ b₂ : ℂ}
    (h₁ : dominatedBy a₁ b₁) (h₂ : dominatedBy a₂ b₂) :
    dominatedBy (a₁*a₂) (b₁*b₂) := by
  refine ⟨by simp [Complex.mul_im,h₁.1,h₂.1],?_⟩
  rw [norm_mul,Complex.mul_re,h₁.1,h₂.1,mul_zero,sub_zero]
  exact mul_le_mul h₁.2 h₂.2 (norm_nonneg _) ((norm_nonneg _).trans h₁.2)

private theorem dominatedBy_sum {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (h : ∀ i ∈ s, dominatedBy (a i) (b i)) :
    dominatedBy (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  constructor
  · change Complex.imLm (∑ i ∈ s, b i) = 0
    rw [map_sum]
    exact sum_eq_zero fun i hi => (h i hi).1
  · change ‖∑ i ∈ s, a i‖ ≤ Complex.reLm (∑ i ∈ s, b i)
    rw [map_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => (h i hi).2)

private theorem dominatedBy_real (a : ℝ) (ha : 0 ≤ a) :
    dominatedBy (a:ℂ) (a:ℂ) := by
  simp [dominatedBy,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]

private theorem coeff_dominated_mul {P Q U V : PowerSeries ℂ}
    (h₀ : ∀ n, dominatedBy (coeff n P) (coeff n U))
    (h₁ : ∀ n, dominatedBy (coeff n Q) (coeff n V)) (n : ℕ) :
    dominatedBy (coeff n (P*Q)) (coeff n (U*V)) := by
  rw [coeff_mul,coeff_mul]
  exact dominatedBy_sum _ _ _ fun k _ => dominatedBy_mul (h₀ k.1) (h₁ k.2)

private theorem coeff_dominated_pow {P Q : PowerSeries ℂ}
    (h : ∀ n, dominatedBy (coeff n P) (coeff n Q)) (k n : ℕ) :
    dominatedBy (coeff n (P^k)) (coeff n (Q^k)) := by
  induction k generalizing n with
  | zero =>
      by_cases hn : n = 0
      · subst n
        simpa using dominatedBy_real 1 zero_le_one
      · simpa [hn] using dominatedBy_real 0 le_rfl
  | succ k ih =>
      simpa only [pow_succ] using coeff_dominated_mul ih h n

private theorem coeff_formalExp_dominated {P Q : PowerSeries ℂ}
    (hP : P.constantCoeff = 0) (hQ : Q.constantCoeff = 0)
    (h : ∀ n, dominatedBy (coeff n P) (coeff n Q)) (n : ℕ) :
    dominatedBy (coeff n ((PowerSeries.exp ℂ).subst P))
      (coeff n ((PowerSeries.exp ℂ).subst Q)) := by
  let hp := HasSubst.of_constantCoeff_zero' hP
  let hq := HasSubst.of_constantCoeff_zero' hQ
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hp.eventually_coeff_pow_eq_zero n).and (hq.eventually_coeff_pow_eq_zero n))
  rw [coeff_subst' hp,coeff_subst' hq]
  have hs₀ : Function.support (fun d => coeff d (PowerSeries.exp ℂ) • coeff n (P^d)) ⊆
      (range N : Set ℕ) := by
    intro d hd
    simp only [mem_coe,mem_range]
    by_contra! hNd
    exact hd (by dsimp only; rw [(hN d hNd).1 n le_rfl,smul_zero])
  have hs₁ : Function.support (fun d => coeff d (PowerSeries.exp ℂ) • coeff n (Q^d)) ⊆
      (range N : Set ℕ) := by
    intro d hd
    simp only [mem_coe,mem_range]
    by_contra! hNd
    exact hd (by dsimp only; rw [(hN d hNd).2 n le_rfl,smul_zero])
  rw [finsum_eq_sum_of_support_subset _ hs₀,finsum_eq_sum_of_support_subset _ hs₁]
  apply dominatedBy_sum _ _ _
  intro k _
  rw [smul_eq_mul,smul_eq_mul]
  apply dominatedBy_mul _ (coeff_dominated_pow h k n)
  simp only [coeff_exp,map_div₀,map_one,map_natCast,← Complex.ofReal_natCast,
    ← Complex.ofReal_one,← Complex.ofReal_div]
  exact dominatedBy_real _ (by positivity)

private theorem countLog_coeff_dominated {r d : ℕ} (u : Fin (r+2) → ℂ) (z : ℂ) (n : ℕ) :
    dominatedBy
      (coeff n (evalCountSeries u z (PowerSeries.logOf (CountCurve.colors r d))))
      (coeff n (evalCountSeries (fun k => (‖u k‖:ℂ)) (‖z‖:ℂ)
        (PowerSeries.logOf (CountCurve.colors r d)))) := by
  rcases n with _ | n
  · simp only [coeff_evalCountSeries]
    simp only [coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_logOf (logOf_colors_constantCoeff r d),map_zero,mul_zero]
    exact dominatedBy_real 0 le_rfl
  · rw [coeff_evalCountSeries,coeff_evalCountSeries,coeff_logOf_colors_eval,
      coeff_logOf_colors_eval,mul_sum,mul_sum]
    apply dominatedBy_sum
    intro i _
    rw [mul_div_assoc',mul_div_assoc',← mul_pow,← mul_pow]
    let w := ‖z‖ * ∏ k, ‖u k‖ ^ i.val.2.val k
    have hw : 0 ≤ w := mul_nonneg (norm_nonneg _) (prod_nonneg fun _ _ => by positivity)
    have hn : ‖z*positiveWeight u i‖ = w := by
      simp only [w,positiveWeight,norm_mul,norm_prod,norm_pow]
    have hreal : (‖z‖:ℂ)*positiveWeight (fun k => (‖u k‖:ℂ)) i = (w:ℂ) := by
      simp [positiveWeight,w]
    rw [hreal,← Complex.ofReal_pow,← Complex.ofReal_natCast,← Complex.ofReal_one,
      ← Complex.ofReal_add,← Complex.ofReal_div]
    refine ⟨Complex.ofReal_im _,?_⟩
    rw [norm_div,norm_pow,hn,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]

private theorem evalCountSeries_scaledLog {r d : ℕ}
    (u : Fin (r+2) → ℂ) (z : ℂ) (t : ℝ) :
    evalCountSeries u z (PowerSeries.C (algebraMap ℝ (CountCurve.R r) t) *
      PowerSeries.logOf (CountCurve.colors r d)) =
      PowerSeries.C (t:ℂ) * evalCountSeries u z (PowerSeries.logOf (CountCurve.colors r d)) := by
  rw [map_mul]
  congr 1
  apply PowerSeries.ext
  intro n
  rw [coeff_evalCountSeries,PowerSeries.coeff_C,PowerSeries.coeff_C]
  split_ifs with hn
  · subst n
    simp
  · simp

private theorem fractionalColor_coeff_dominated {r d : ℕ}
    (u : Fin (r+2) → ℂ) (z : ℂ) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    let F := (PowerSeries.binomialSeries ℝ t).subst (CountCurve.colors r d-1)
    dominatedBy (coeff n (evalCountSeries u z F))
      (coeff n (evalCountSeries (fun k => (‖u k‖:ℂ)) (‖z‖:ℂ) F)) := by
  dsimp only
  rw [normalizedBinomial_eq_exp _ (logOf_colors_constantCoeff r d)]
  let L := PowerSeries.C (algebraMap ℝ (CountCurve.R r) t) *
    PowerSeries.logOf (CountCurve.colors r d)
  have hL : L.constantCoeff = 0 := by
    simp [L,PowerSeries.constantCoeff_logOf (logOf_colors_constantCoeff r d)]
  rw [evalCountSeries_subst_exp u z L hL,evalCountSeries_subst_exp _ _ L hL]
  have hzero (v : Fin (r+2) → ℂ) (w : ℂ) : (evalCountSeries v w L).constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_evalCountSeries,coeff_zero_eq_constantCoeff_apply,hL]
    simp
  refine coeff_formalExp_dominated (hzero _ _) (hzero _ _) (fun k => ?_) n
  change dominatedBy (coeff k (evalCountSeries u z (PowerSeries.C (algebraMap ℝ (CountCurve.R r) t) *
      PowerSeries.logOf (CountCurve.colors r d)))) _
  rw [evalCountSeries_scaledLog,show evalCountSeries (fun k => (‖u k‖:ℂ)) (‖z‖:ℂ) L =
      PowerSeries.C (t:ℂ) * evalCountSeries (fun k => (‖u k‖:ℂ)) (‖z‖:ℂ)
        (PowerSeries.logOf (CountCurve.colors r d)) from evalCountSeries_scaledLog _ _ t,
    coeff_C_mul,coeff_C_mul]
  exact dominatedBy_mul (dominatedBy_real t ht) (countLog_coeff_dominated u z k)

private theorem mixedColorCoeff_eq_normalizedCoeff {r : ℕ} (x : Configuration r) (j : ℕ) (t : ℝ) :
    CountCurve.mixedColorCoeff x j t = PowerSeries.coeff j
      ((PowerSeries.binomialSeries ℝ (1-t)).subst (CountCurve.colors r x.a-1) *
        (PowerSeries.binomialSeries ℝ t).subst (CountCurve.colors r x.b-1)) := by
  exact coeff_fractionalPair_eq_subst j t

/-- On real radii, a mixed count coefficient is nonnegative and dominates
the modulus of its value at every complex point with those radii. -/
theorem norm_mixedColorCoeff_le {r : ℕ} (x : Configuration r) (u : Fin (r+2) → ℂ)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (j : ℕ) :
    let P := CountCurve.mixedColorCoeff x j t
    let q := MvPolynomial.eval₂Hom Complex.ofRealHom (fun k => (‖u k‖:ℂ)) P
    q.im = 0 ∧ ‖MvPolynomial.eval₂Hom Complex.ofRealHom u P‖ ≤ q.re := by
  dsimp only
  rw [mixedColorCoeff_eq_normalizedCoeff]
  have h := coeff_dominated_mul
    (fractionalColor_coeff_dominated (d:=x.a) u 1 (1-t) (sub_nonneg.mpr ht'))
    (fractionalColor_coeff_dominated (d:=x.b) u 1 t ht) j
  simpa only [dominatedBy,← map_mul,coeff_evalCountSeries,norm_one,Complex.ofReal_one,
    one_pow,one_mul] using h

/-- The real pressure of the mixed positive-color partition function. -/
def mixedColorPressure {r : ℕ} (x : Configuration r) (t : ℝ)
    (u : Fin (r+2) → ℝ) (ξ : ℝ) : ℝ :=
  (1-t)*positiveCountPressure x.a u ξ+t*positiveCountPressure x.b u ξ

private theorem positiveCountPressure_ofReal {r d : ℕ} (u : Fin (r+2) → ℝ) (ξ : ℝ)
    (h : ∀ i : PositiveAlphabet r d, Real.exp ξ*positiveWeight u i < 1) :
    (∑ i : PositiveAlphabet r d, -Complex.log
      (1-(Real.exp ξ:ℂ)*positiveWeight (fun k => (u k:ℂ)) i)) =
        (positiveCountPressure d u ξ:ℂ) := by
  simp only [positiveCountPressure,Complex.ofReal_sum,Complex.ofReal_neg]
  apply sum_congr rfl
  intro i _
  have hu : positiveWeight (fun k => (u k:ℂ)) i = ((positiveWeight u i:ℝ):ℂ) := by
    simp [positiveWeight]
  rw [hu,← Complex.ofReal_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.ofReal_log (sub_pos.mpr (h i)).le]

/-- At an admissible count radius, the positive mixed real partition
function bounds the absolute sum over any selected complex count terms. -/
theorem sum_norm_mixedColorCoeff_le {r : ℕ} (x : Configuration r) (u : Fin (r+2) → ℂ)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (ξ : ℝ) (s : Finset ℕ)
    (h₀ : ∀ i : PositiveAlphabet r x.a, Real.exp ξ*positiveWeight (fun k => ‖u k‖) i < 1)
    (h₁ : ∀ i : PositiveAlphabet r x.b, Real.exp ξ*positiveWeight (fun k => ‖u k‖) i < 1) :
    (∑ j ∈ s, Real.exp (ξ*j)*‖MvPolynomial.eval₂Hom Complex.ofRealHom u
        (CountCurve.mixedColorCoeff x j t)‖) ≤ Real.exp (mixedColorPressure x t (fun k => ‖u k‖) ξ) := by
  let ρ (k : Fin (r+2)) : ℝ := ‖u k‖
  let v (k : Fin (r+2)) : ℂ := (ρ k:ℂ)
  let z : ℂ := (Real.exp ξ:ℂ)
  let P := (PowerSeries.binomialSeries ℝ (1-t)).subst (CountCurve.colors r x.a-1)
  let Q := (PowerSeries.binomialSeries ℝ t).subst (CountCurve.colors r x.b-1)
  have hconv {d : ℕ} (hd : ∀ i : PositiveAlphabet r d, Real.exp ξ*positiveWeight ρ i < 1)
      (i : PositiveAlphabet r d) : ‖z*positiveWeight v i‖ < 1 := by
    simpa only [z,v,ρ,positiveWeight,norm_mul,norm_prod,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (norm_nonneg (u _)),abs_of_pos (Real.exp_pos ξ)] using hd i
  obtain ⟨hp,hP⟩ := eval_fractionalColor_hasSum (d:=x.a) v z (1-t) (hconv h₀)
  obtain ⟨hq,hQ⟩ := eval_fractionalColor_hasSum (d:=x.b) v z t (hconv h₁)
  have hF : HasSum (fun j => coeff j (evalCountSeries v z (P*Q)))
      (Real.exp (mixedColorPressure x t ρ ξ):ℂ) := by
    rw [map_mul]
    apply (CountCurve.summable_norm_coeff_mul hp hq).of_norm.hasSum_iff.mpr
    rw [CountCurve.tsum_coeff_mul hp hq,hP.tsum_eq,hQ.tsum_eq,← Complex.exp_add]
    dsimp only [z,v]
    rw [positiveCountPressure_ofReal ρ ξ h₀,positiveCountPressure_ofReal ρ ξ h₁]
    simp only [mixedColorPressure,Complex.ofReal_exp,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_sub,Complex.ofReal_one]
  have hRe := Complex.reCLM.hasSum hF
  change HasSum (fun j => (coeff j (evalCountSeries v z (P*Q))).re)
    (Real.exp (mixedColorPressure x t ρ ξ)) at hRe
  have hdom (j : ℕ) : Real.exp (ξ*j)*‖MvPolynomial.eval₂Hom Complex.ofRealHom u
      (CountCurve.mixedColorCoeff x j t)‖ ≤ (coeff j (evalCountSeries v z (P*Q))).re := by
    have h := (norm_mixedColorCoeff_le x u t ht ht' j).2
    change ‖MvPolynomial.eval₂Hom Complex.ofRealHom u (CountCurve.mixedColorCoeff x j t)‖ ≤
      (MvPolynomial.eval₂Hom Complex.ofRealHom v (CountCurve.mixedColorCoeff x j t)).re at h
    rw [coeff_evalCountSeries,← mixedColorCoeff_eq_normalizedCoeff x j t]
    dsimp only [z]
    rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      mul_comm ξ,Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  refine (sum_le_sum fun j _ => hdom j).trans ?_
  rw [← hRe.tsum_eq]
  exact hRe.summable.sum_le_tsum _ fun j _ => (by positivity : 0 ≤ Real.exp (ξ*j)*‖_‖) |>.trans (hdom j)

/-- An outer count tilt suppresses selected coefficients of the actual
mixed interpolation whenever their indices lie on the tilted side of m. -/
theorem sum_norm_mixedColorCoeff_tilt_le {r : ℕ} (x : Configuration r)
    (u : Fin (r+2) → ℂ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ξ τ m : ℝ) (s : Finset ℕ) (hs : ∀ j ∈ s, τ*m ≤ τ*j)
    (h₀ : ∀ i : PositiveAlphabet r x.a, Real.exp (ξ+τ)*positiveWeight (fun k => ‖u k‖) i < 1)
    (h₁ : ∀ i : PositiveAlphabet r x.b, Real.exp (ξ+τ)*positiveWeight (fun k => ‖u k‖) i < 1) :
    (∑ j ∈ s, Real.exp (ξ*j)*‖MvPolynomial.eval₂Hom Complex.ofRealHom u
      (CountCurve.mixedColorCoeff x j t)‖) ≤
      Real.exp (mixedColorPressure x t (fun k => ‖u k‖) (ξ+τ)-τ*m) := by
  rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _),sum_mul]
  refine (sum_le_sum fun j hj => ?_).trans (sum_norm_mixedColorCoeff_le x u t ht ht' (ξ+τ) s h₀ h₁)
  rw [mul_right_comm,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hs j hj])) (norm_nonneg _)

end
end Foulkes.FixedScale.Transition
