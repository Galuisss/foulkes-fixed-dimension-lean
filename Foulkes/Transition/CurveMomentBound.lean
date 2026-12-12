import Foulkes.Transition.CountCenteredPressure
import Mathlib.Analysis.Complex.CauchyIntegral

namespace Foulkes.FixedScale.Transition

open Finset
open scoped BigOperators Classical
noncomputable section

/-- Cauchy's derivative bound on a closed complex disk. -/
theorem norm_iteratedDeriv_le_of_disk_bound {F : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (Metric.closedBall 0 R))
    (hM : ∀ w ∈ Metric.sphere (0:ℂ) R, ‖F w‖ ≤ M) (k : ℕ) :
    ‖iteratedDeriv k F 0‖ ≤ k.factorial*M/R^k := by
  have hi := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (c:=(0:ℂ))
    (f:=fun w => (1/(w-0)^(k+1):ℂ) • F w) (C:=M/R^(k+1)) hR.le (fun w hw => by
      have hnorm : ‖w‖ = R := by simpa using hw
      rw [norm_smul,sub_zero,norm_div,norm_one,norm_pow,hnorm,div_mul_eq_mul_div,one_mul]
      exact div_le_div_of_nonneg_right (hM w hw) (by positivity))
  rw [hF.circleIntegral_one_div_sub_center_pow_smul hR k,smul_smul] at hi
  have hne : (2*(Real.pi:ℂ)*Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [show (2*(Real.pi:ℂ)*Complex.I)⁻¹*(2*(Real.pi:ℂ)*Complex.I/k.factorial) =
      (k.factorial:ℂ)⁻¹ by field_simp [hne],norm_smul,norm_inv,norm_natCast] at hi
  have hb := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (k.factorial:ℝ))
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul] at hb
  refine hb.trans_eq ?_
  rw [pow_succ,← mul_div_assoc,← mul_div_assoc]
  field_simp [hR.ne']

/-- Radial variance at the edge of a complex log-count disk. -/
def countDiskVariance {r : ℕ} (d : ℕ) (u : Fin (r+2) → ℂ) (z : ℂ) (R : ℝ) : ℝ :=
  ∑ i : PositiveAlphabet r d, (‖z*positiveWeight u i‖*Real.exp R)/
    (1-‖z*positiveWeight u i‖*Real.exp R)^2

/-- The complex log-count pressure after removing its value and saddle tilt. -/
def centeredComplexMixedColorPressure {r : ℕ} (x : Configuration r) (t s : ℝ)
    (u : Fin (r+2) → ℂ) (z w : ℂ) : ℂ :=
  complexMixedColorPressure x t u (z*Complex.exp w)-complexMixedColorPressure x t u z-(s:ℂ)*w

/-- The centered count moments, with an arbitrary holomorphic insertion
of bounded magnitude, are controlled by the first-moment discrepancy
and radial variance. The disk radius may vary with every configuration. -/
theorem norm_iteratedDeriv_exp_centeredMixedColorPressure_mul_le {r : ℕ} (x : Configuration r)
    (t s : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (u : Fin (r+2) → ℂ) (z : ℂ)
    {R D₀ : ℝ} (hR : 0 < R)
    (h₀ : ∀ i : PositiveAlphabet r x.a, ‖z*positiveWeight u i‖*Real.exp R < 1)
    (h₁ : ∀ i : PositiveAlphabet r x.b, ‖z*positiveWeight u i‖*Real.exp R < 1)
    (D : ℂ → ℂ) (hD : DifferentiableOn ℂ D (Metric.closedBall 0 R))
    (hDb : ∀ w ∈ Metric.sphere (0:ℂ) R, ‖D w‖ ≤ D₀) (k : ℕ) :
    let m := (1-t)*complexPositiveCountMean x.a u z+t*complexPositiveCountMean x.b u z
    let V := (1-t)*countDiskVariance x.a u z R+t*countDiskVariance x.b u z R
    ‖iteratedDeriv k (fun w => Complex.exp (centeredComplexMixedColorPressure x t s u z w)*D w) 0‖ ≤
      k.factorial * (Real.exp (R*‖m-s‖+V*R^2)*D₀) / R^k := by
  dsimp only
  let m := (1-(t:ℂ))*complexPositiveCountMean x.a u z+t*complexPositiveCountMean x.b u z
  let V := (1-t)*countDiskVariance x.a u z R+t*countDiskVariance x.b u z R
  let F := centeredComplexMixedColorPressure x t s u z
  have diff (d : ℕ) (hd : ∀ i : PositiveAlphabet r d, ‖z*positiveWeight u i‖*Real.exp R < 1) :
      DifferentiableOn ℂ (fun w => complexPositiveCountPressure d u (z*Complex.exp w))
        (Metric.closedBall (0:ℂ) R) := by
    intro w hw
    apply (complexPositiveCountPressure_hasDerivAt_logShift u z w ?_).differentiableAt.differentiableWithinAt
    intro i
    rw [mul_right_comm z,norm_mul]
    exact (mul_le_mul_of_nonneg_left
      ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by simpa using hw)))
      (norm_nonneg _)).trans_lt (hd i)
  have hF : DifferentiableOn ℂ F (Metric.closedBall 0 R) := by
    unfold F centeredComplexMixedColorPressure complexMixedColorPressure
    exact (((diff x.a h₀).const_mul _).add ((diff x.b h₁).const_mul _)).sub
      (differentiableOn_const _) |>.sub (differentiableOn_id.const_mul _)
  refine norm_iteratedDeriv_le_of_disk_bound hR (hF.cexp.mul hD) (fun w hw => ?_) k
  have hw' : ‖w‖ = R := by simpa using hw
  have hA := norm_complexPositiveCountPressure_sub_linear_le u z hR.le h₀ hw'.le
  have hB := norm_complexPositiveCountPressure_sub_linear_le u z hR.le h₁ hw'.le
  have hLin :
      ‖F w‖ ≤ R*‖m-s‖+V*R^2 := by
    have he : F w =
        ((1-t)*(complexPositiveCountPressure x.a u (z*Complex.exp w)-complexPositiveCountPressure x.a u z -
            complexPositiveCountMean x.a u z*w) +
          t*(complexPositiveCountPressure x.b u (z*Complex.exp w)-complexPositiveCountPressure x.b u z -
            complexPositiveCountMean x.b u z*w)) + (m-s)*w := by
      unfold F m centeredComplexMixedColorPressure complexMixedColorPressure
      ring
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans ?_
    simp only [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht'),abs_of_nonneg ht,hw']
    have h := add_le_add (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr ht'))
      (mul_le_mul_of_nonneg_left hB ht)
    rw [hw'] at h
    dsimp only [V,countDiskVariance]
    linarith only [h]
  change ‖Complex.exp (F w)*D w‖ ≤ Real.exp (R*‖m-s‖+V*R^2)*D₀
  rw [norm_mul]
  exact mul_le_mul ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hLin))
    (hDb w hw) (norm_nonneg _) (Real.exp_pos _).le

end
end Foulkes.FixedScale.Transition
