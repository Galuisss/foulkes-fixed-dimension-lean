import Foulkes.Transition.CurveIntegral

namespace Foulkes.FixedScale.CountCurve

open Finset MeasureTheory Foulkes.Finite
open scoped BigOperators
noncomputable section

local instance : Fact (0 < (2:ℝ)*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

/-- The true finite negative interpolation derivative evaluated
before spatial character extraction. -/
def negativeDerivativeKernel {r : ℕ} (x : Configuration r) (J : ℕ) (t : ℝ)
    (y : Fin (r+2) → ℂ) : ℂ :=
  -(∑ j ∈ range (J+1),
    (axisMixInsertionValue x j t (y 0) * MvPolynomial.eval₂Hom Complex.ofRealHom y (mixedColorCoeff x j t) +
      axisMixValue x j t (y 0) * MvPolynomial.eval₂Hom Complex.ofRealHom y (mixedColorDerivative x j t)))

private theorem continuous_axisSeriesLog_angular {r : ℕ} (ρ : Fin (r+2) → ℂ)
    (hρ : ‖ρ 0‖ < 1) (d n : ℕ) :
    Continuous (fun θ : Fin (r+2) → Angle => axisSeriesLog (angularPoint ρ θ 0) d n) := by
  have hP : Continuous (fun θ : Fin (r+2) → Angle => angularPoint ρ θ 0) :=
    continuous_const.mul ((fourier 1).continuous.comp (continuous_apply 0))
  have hlog (m : ℕ) (hm : m ≠ 0) :
      Continuous (fun θ : Fin (r+2) → Angle => Complex.log (1-(angularPoint ρ θ 0)^m)) := by
    rw [continuous_iff_continuousAt]
    intro θ
    apply ContinuousAt.clog (continuous_const.sub (hP.pow m)).continuousAt
    apply Complex.mem_slitPlane_of_norm_lt_one (z := -(angularPoint ρ θ 0)^m)
    rw [norm_neg,norm_pow]
    have hq : ‖angularPoint ρ θ 0‖ < 1 := by simpa [angularPoint] using hρ
    exact pow_lt_one₀ (norm_nonneg _) hq hm
  unfold axisSeriesLog
  exact (continuous_finsetSum _ (fun i _ => hlog _ (Nat.succ_ne_zero _))).sub
    (continuous_finsetSum _ (fun i _ => hlog _ (Nat.succ_ne_zero _)))

private theorem continuous_eval₂_onTorus {r : ℕ} (ρ : Fin (r+2) → ℂ) (P : R r) :
    Continuous (fun θ : Fin (r+2) → Angle => P.eval₂ Complex.ofRealHom (angularPoint ρ θ)) := by
  simp_rw [MvPolynomial.eval₂_eq']
  apply continuous_finsetSum
  intro b _
  apply continuous_const.mul
  exact continuous_finsetProd _ fun i _ =>
    (continuous_const.mul ((fourier 1).continuous.comp (continuous_apply i))).pow _

private theorem axisMixValue_continuous {r : ℕ} (x : Configuration r) (j : ℕ) (t : ℝ)
    (ρ : Fin (r+2) → ℂ) (hρ : ‖ρ 0‖ < 1) :
    Continuous (fun θ : Fin (r+2) → Angle => axisMixValue x j t (angularPoint ρ θ 0)) :=
  ((continuous_const.mul (continuous_axisSeriesLog_angular ρ hρ x.a (x.b-j))).add
    (continuous_const.mul (continuous_axisSeriesLog_angular ρ hρ x.b (x.a-j)))).cexp

private theorem axisMixInsertionValue_continuous {r : ℕ} (x : Configuration r) (j : ℕ) (t : ℝ)
    (ρ : Fin (r+2) → ℂ) (hρ : ‖ρ 0‖ < 1) :
    Continuous (fun θ : Fin (r+2) → Angle => axisMixInsertionValue x j t (angularPoint ρ θ 0)) :=
  (axisMixValue_continuous x j t ρ hρ).mul ((continuous_axisSeriesLog_angular ρ hρ x.b (x.a-j)).sub
    (continuous_axisSeriesLog_angular ρ hρ x.a (x.b-j)))

/-- The actual negative derivative is continuous on every admissible
spatial contour. -/
theorem negativeDerivativeKernel_continuous {r : ℕ} (x : Configuration r) (J : ℕ) (t : ℝ)
    (ρ : Fin (r+2) → ℂ) (hρ : ‖ρ 0‖ < 1) :
    Continuous (fun θ : Fin (r+2) → Angle => negativeDerivativeKernel x J t (angularPoint ρ θ)) := by
  simp only [negativeDerivativeKernel,MvPolynomial.coe_eval₂Hom]
  exact (continuous_finsetSum _ fun j _ =>
    ((axisMixInsertionValue_continuous x j t ρ hρ).mul (continuous_eval₂_onTorus ρ _)).add
      ((axisMixValue_continuous x j t ρ hρ).mul (continuous_eval₂_onTorus ρ _))).neg

/-- A single spatial Haar integral of the actual differentiated
kernel, with all Weyl factors and extraction powers displayed. -/
theorem negativeDerivative_mul_radius_eq_integral {r : ℕ} (x : Configuration r) (J : ℕ) (t : ℝ)
    (ρ : Fin (r+2) → ℂ) (hρ : ‖ρ 0‖ < 1) :
    let δ := weightStaircase (r+2)
    let m := stripExponent (fun i => x.rows i.succ+δ i)
    let D : R r := realMap r (∏ i, (1-MvPolynomial.X i))
    let V := realMap r (stripAlternant δ)
    (-((deriv (curve x J) t:ℝ):ℂ))*(∏ i, ρ i^m i) =
      ∫ θ, negativeDerivativeKernel x J t (angularPoint ρ θ) *
        ((D*V).eval₂ Complex.ofRealHom (angularPoint ρ θ)) *
        angularCharacter (fun i => -(m i:ℤ)) θ ∂angularHaar (Fin (r+2)) := by
  let δ := weightStaircase (r+2)
  let m := stripExponent (fun i => x.rows i.succ+δ i)
  let D : R r := realMap r (∏ i, (1-MvPolynomial.X i))
  let V := realMap r (stripAlternant δ)
  let μ := angularHaar (Fin (r+2))
  let : IsFiniteMeasure μ := by unfold μ angularHaar; infer_instance
  let y := angularPoint ρ
  let χ := angularCharacter (fun i => -(m i:ℤ))
  let A (j : ℕ) (θ : Fin (r+2) → Angle) :=
    axisMixValue x j t (y θ 0)
  let B (j : ℕ) (θ : Fin (r+2) → Angle) :=
    axisMixInsertionValue x j t (y θ 0)
  let F (j : ℕ) (θ : Fin (r+2) → Angle) :=
    B j θ*(D*mixedColorCoeff x j t*V).eval₂ Complex.ofRealHom (y θ)*χ θ
  let G (j : ℕ) (θ : Fin (r+2) → Angle) :=
    A j θ*(D*mixedColorDerivative x j t*V).eval₂ Complex.ofRealHom (y θ)*χ θ
  have hχ : Continuous χ := angularCharacter_continuous _
  have hA (j : ℕ) : Continuous (A j) := axisMixValue_continuous x j t ρ hρ
  have hB (j : ℕ) : Continuous (B j) := axisMixInsertionValue_continuous x j t ρ hρ
  have hF (j : ℕ) : Integrable (F j) μ :=
    (((hB j).mul (continuous_eval₂_onTorus ρ _)).mul hχ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hG (j : ℕ) : Integrable (G j) μ :=
    (((hA j).mul (continuous_eval₂_onTorus ρ _)).mul hχ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (θ : Fin (r+2) → Angle) :
      negativeDerivativeKernel x J t (y θ)*(D*V).eval₂ Complex.ofRealHom (y θ)*χ θ =
        -(∑ j ∈ range (J+1), (F j θ+G j θ)) := by
    unfold negativeDerivativeKernel
    rw [neg_mul,neg_mul,sum_mul,sum_mul]
    congr 1
    apply sum_congr rfl
    intro j _
    simp only [F,G,A,B,MvPolynomial.eval₂_mul,MvPolynomial.coe_eval₂Hom]
    ring
  change (-((deriv (curve x J) t:ℝ):ℂ))*(∏ i, ρ i^m i) =
    ∫ θ, negativeDerivativeKernel x J t (y θ)*(D*V).eval₂ Complex.ofRealHom (y θ)*χ θ ∂μ
  rw [neg_mul,curveDerivative_mul_radius_eq_axisIntegrals x J t ρ hρ]
  simp_rw [he]
  have hInt : (∫ θ, ∑ j ∈ range (J+1), (F j θ+G j θ) ∂μ) =
      ∑ j ∈ range (J+1), (∫ θ, F j θ+G j θ ∂μ) :=
    integral_finsetSum _ (fun j _ => (hF j).add (hG j))
  rw [integral_neg,hInt]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [integral_add (hF j) (hG j)]
  rfl

end
end Foulkes.FixedScale.CountCurve
