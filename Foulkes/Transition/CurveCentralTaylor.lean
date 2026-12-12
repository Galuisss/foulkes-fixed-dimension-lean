import Foulkes.Transition.CurveCountIntegral
import Foulkes.Transition.CurveMomentBound

namespace Foulkes.FixedScale.Transition

open Finset CountCurve
open scoped BigOperators
noncomputable section

/-- The complex mixed zero-color logarithm with the real count extended
to a complex displacement around the chosen center. -/
def complexMixedAxisPressure {r : ℕ} (x : Configuration r) (p : ℂ)
    (t s : ℝ) (w : ℂ) : ℂ :=
  (1-t)*axisLogComplex p x.a x.b s w+t*axisLogComplex p x.b x.a s w

/-- The zero-color count multiplier after removing its value and the
real count tilt. -/
def centeredAxisMultiplier {r : ℕ} (x : Configuration r) (p : ℂ)
    (t s ξ : ℝ) (u : ℂ) : ℂ :=
  Complex.exp (complexMixedAxisPressure x p t s u-complexMixedAxisPressure x p t s 0-(ξ:ℂ)*u)

private theorem axisLogComplex_center_at_nat (p : ℂ) (d n j : ℕ) (s : ℝ) :
    axisLogComplex p d n s ((j:ℂ)-s) = axisLogComplex p d n j 0 := by
  unfold axisLogComplex axisNumeratorAt
  congr 1
  apply sum_congr rfl
  intro i _
  congr 2
  push_cast
  ring

/-- At each retained integer count, extracting the common saddle
factor leaves precisely the two centered multipliers used for Taylor
expansion. -/
theorem negative_mixedInsertion_eq_centered {r : ℕ} (x : Configuration r)
    (p : ℂ) (y : Fin (r+2) → ℂ) (hy : y 0 = Complex.exp p)
    (t s ξ : ℝ) (j : ℕ) (hja : j ≤ x.a) (hjb : j ≤ x.b) :
    let z : ℂ := (Real.exp ξ:ℂ)
    let u : ℂ := j-s
    let K := centeredAxisMultiplier x p t s ξ u
    let A := axisLogComplex p x.a x.b s u-axisLogComplex p x.b x.a s u
    let c := z^j*MvPolynomial.eval₂Hom Complex.ofRealHom y (mixedColorCoeff x j t)
    let d := z^j*MvPolynomial.eval₂Hom Complex.ofRealHom y (mixedColorDerivative x j t);
    (-(axisMixInsertionValue x j t (y 0)*MvPolynomial.eval₂Hom Complex.ofRealHom y
        (mixedColorCoeff x j t)+axisMixValue x j t (y 0)*MvPolynomial.eval₂Hom Complex.ofRealHom y
        (mixedColorDerivative x j t)) =
      Complex.exp (complexMixedAxisPressure x p t s 0-(s:ℂ)*ξ)*(K*A*c-K*d)) := by
  dsimp only
  have he₀ := axisLogComplex_eq_axisSeriesLog (p:=p) x.a x.b j hjb
  have he₁ := axisLogComplex_eq_axisSeriesLog (p:=p) x.b x.a j hja
  have h₀ := (axisLogComplex_center_at_nat p x.a x.b j s).trans he₀
  have h₁ := (axisLogComplex_center_at_nat p x.b x.a j s).trans he₁
  have hExp :
      Complex.exp (complexMixedAxisPressure x p t s 0-(s:ℂ)*ξ) *
        centeredAxisMultiplier x p t s ξ ((j:ℂ)-s) * (Real.exp ξ:ℂ)^j =
      axisMixValue x j t (y 0) := by
    rw [centeredAxisMultiplier,Complex.ofReal_exp,← Complex.exp_nat_mul,
      ← Complex.exp_add,← Complex.exp_add]
    unfold axisMixValue complexMixedAxisPressure
    rw [hy,h₀,h₁]
    congr 1
    ring
  rw [h₀,h₁,← hy,axisMixInsertionValue]
  calc
    _ = axisMixValue x j t (y 0) *
        ((axisSeriesLog (y 0) x.a (x.b-j)-axisSeriesLog (y 0) x.b (x.a-j))*
          MvPolynomial.eval₂Hom Complex.ofRealHom y (mixedColorCoeff x j t) -
          MvPolynomial.eval₂Hom Complex.ofRealHom y (mixedColorDerivative x j t)) := by ring
    _ = _ := by rw [← hExp]; ring

/-- Taylor polynomial of a count multiplier about the center. -/
def countTaylor (f : ℂ → ℂ) (k : ℕ) (w : ℂ) : ℂ :=
  ∑ i ∈ range (k+1), ((i.factorial:ℂ)⁻¹*iteratedDeriv i f 0)*w^i

/-- A finite count sum with two holomorphic multipliers may be
replaced by the Taylor polynomials on its central window. Absolute
coefficient sums account for the error even with complex phases. -/
theorem norm_sub_countTaylor_sum_le (S : Finset ℕ) (s : ℝ)
    (c d : ℕ → ℂ) (F G : ℂ → ℂ) {R ε B C : ℝ}
    (hR : 0 < R) (hεR : ε ≤ R/2) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hF : DifferentiableOn ℂ F (Metric.closedBall 0 R))
    (hG : DifferentiableOn ℂ G (Metric.closedBall 0 R))
    (hFbound : ∀ w ∈ Metric.sphere (0:ℂ) R, ‖F w‖ ≤ B)
    (hGbound : ∀ w ∈ Metric.sphere (0:ℂ) R, ‖G w‖ ≤ C)
    (hS : ∀ j ∈ S, ‖(j:ℂ)-(s:ℂ)‖ ≤ ε) (k : ℕ) :
    ‖(∑ j ∈ S, (F ((j:ℂ)-s)*c j-G ((j:ℂ)-s)*d j))-
      (∑ j ∈ S, (countTaylor F k ((j:ℂ)-s)*c j-countTaylor G k ((j:ℂ)-s)*d j))‖ ≤
      2*(ε/R)^(k+1)*(B*(∑ j ∈ S, ‖c j‖)+C*(∑ j ∈ S, ‖d j‖)) := by
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ S, ((2*B*(ε/R)^(k+1))*‖c j‖+(2*C*(ε/R)^(k+1))*‖d j‖) := by
      apply sum_le_sum
      intro j hj
      let u := (j:ℂ)-s
      have hFR := Foulkes.PaperLib.norm_sub_taylor_sum_le_of_differentiableOn_closedBall
        hR hF hFbound ((hS j hj).trans hεR) k
      have hGR := Foulkes.PaperLib.norm_sub_taylor_sum_le_of_differentiableOn_closedBall
        hR hG hGbound ((hS j hj).trans hεR) k
      have hP : (‖u‖/R)^(k+1) ≤ (ε/R)^(k+1) :=
        pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hR.le)
          (div_le_div_of_nonneg_right (hS j hj) hR.le) _
      change ‖F u*c j-G u*d j-(countTaylor F k u*c j-countTaylor G k u*d j)‖ ≤ _
      rw [show F u*c j-G u*d j-(countTaylor F k u*c j-countTaylor G k u*d j) =
        (F u-countTaylor F k u)*c j-(G u-countTaylor G k u)*d j by ring]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (hFR.trans
        (mul_le_mul_of_nonneg_left hP (by positivity))) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hGR.trans
          (mul_le_mul_of_nonneg_left hP (by positivity))) (norm_nonneg _))
    _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum]; ring

/-- The zeroth full-count moment of the two axis Taylor multipliers
is exactly the analytic pressure multiplied by the insertion at the
real-centered count. -/
theorem mixedCount_zeroMoment_eq {r : ℕ} (x : Configuration r) (p : ℂ)
    (y : Fin (r+2) → ℂ) (z : ℂ) (t s R : ℝ) (hR : 0 < R)
    (h₀ : ∀ i : PositiveAlphabet r x.a, ‖z*positiveWeight y i‖*Real.exp R < 1)
    (h₁ : ∀ i : PositiveAlphabet r x.b, ‖z*positiveWeight y i‖*Real.exp R < 1) :
    let A := axisLogComplex p x.a x.b s 0-axisLogComplex p x.b x.a s 0
    A * (∑' j : ℕ, z^j*MvPolynomial.eval₂Hom Complex.ofRealHom y (mixedColorCoeff x j t)) -
      (∑' j : ℕ, z^j*MvPolynomial.eval₂Hom Complex.ofRealHom y (mixedColorDerivative x j t)) =
      Complex.exp (complexMixedColorPressure x t y z)*complexCountInsertion x.a x.b p y z s 0 := by
  dsimp only
  have hA := iteratedDeriv_mixedColorMoments x y z t s R hR h₀ h₁ 0
  have hB := iteratedDeriv_mixedColorInsertionMoments x y z t s R hR h₀ h₁ 0
  simp only [iteratedDeriv_zero,mul_zero,Complex.exp_zero,mul_one,one_mul,pow_zero] at hA hB
  rw [← hA,← hB,complexCountInsertion]
  ring

end
end Foulkes.FixedScale.Transition
