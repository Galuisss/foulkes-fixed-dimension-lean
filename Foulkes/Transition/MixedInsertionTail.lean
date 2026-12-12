import Foulkes.Transition.CurveCountIntegral
import Foulkes.Transition.MixedCountTails

namespace Foulkes.FixedScale.Transition

open Finset Real MeasureTheory CountCurve
open scoped BigOperators Classical
noncomputable section

local instance : Fact (0 < (2:ℝ)*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

private theorem complexPositiveCountPressure_re_le {r d : ℕ}
    (u : Fin (r+2) → ℂ) (ξ : ℝ) (α : Angle)
    (h : ∀ i : PositiveAlphabet r d, exp ξ*positiveWeight (fun k => ‖u k‖) i < 1) :
    (complexPositiveCountPressure d u ((exp ξ:ℂ)*fourier 1 α)).re ≤
      positiveCountPressure d (fun k => ‖u k‖) ξ := by
  unfold complexPositiveCountPressure positiveCountPressure
  change Complex.reLm (∑ i : PositiveAlphabet r d, -Complex.log _) ≤ _
  rw [map_sum]
  apply sum_le_sum
  intro i _
  let a := (exp ξ:ℂ)*fourier 1 α*positiveWeight u i
  have hphase : ‖(fourier 1 α:ℂ)‖ = 1 := Circle.norm_coe _
  have hNorm : ‖a‖ = exp ξ*positiveWeight (fun k => ‖u k‖) i := by
    simp only [a,norm_mul,hphase,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos ξ),
      positiveWeight,norm_prod,norm_pow]
  have hpos : 0 < 1-‖a‖ := sub_pos.mpr (hNorm.trans_lt (h i))
  have hd := norm_sub_norm_le (1:ℂ) a
  rw [norm_one] at hd
  change (-Complex.log (1-a)).re ≤ _
  rw [Complex.neg_re,Complex.log_re,← hNorm]
  exact neg_le_neg (Real.log_le_log hpos hd)

private theorem norm_mixedColorExp_le {r : ℕ} (x : Configuration r)
    (u : Fin (r+2) → ℂ) (t ξ : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (α : Angle)
    (h₀ : ∀ i : PositiveAlphabet r x.a, exp ξ*positiveWeight (fun k => ‖u k‖) i < 1)
    (h₁ : ∀ i : PositiveAlphabet r x.b, exp ξ*positiveWeight (fun k => ‖u k‖) i < 1) :
    ‖Complex.exp ((1-t)*complexPositiveCountPressure x.a u ((exp ξ:ℂ)*fourier 1 α) +
      t*complexPositiveCountPressure x.b u ((exp ξ:ℂ)*fourier 1 α))‖ ≤
      exp (mixedColorPressure x t (fun k => ‖u k‖) ξ) := by
  rw [Complex.norm_exp]
  apply exp_le_exp.mpr
  simp only [Complex.add_re,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mixedColorPressure]
  exact add_le_add (mul_le_mul_of_nonneg_left (complexPositiveCountPressure_re_le u ξ α h₀)
    (sub_nonneg.mpr ht')) (mul_le_mul_of_nonneg_left (complexPositiveCountPressure_re_le u ξ α h₁) ht)

/-- Fourier damping on the positive-color contour carries through
the actual selected derivative sum together with the count tilt. -/
theorem sum_norm_mixedTermInsertions_tilt_damping_le {r : ℕ} (x : Configuration r)
    (p : ℂ) (u : Fin (r+2) → ℂ) {v t s τ m M D : ℝ}
    (hv : v < 0) (hu : ‖u 0‖ = exp v) (hpu : u 0 = Complex.exp p) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hsa : s < (x.a:ℝ)+1) (hsb : s < (x.b:ℝ)+1)
    (S : Finset ℕ) (hS : ∀ j ∈ S, j ≤ x.a ∧ j ≤ x.b ∧ τ*m ≤ τ*j) (hM : 0 ≤ M)
    (h₀ : ∀ i : PositiveAlphabet r x.a,
      exp (interpolatedCountTilt x.a x.b v t s+τ)*positiveWeight (fun k => ‖u k‖) i < 1)
    (h₁ : ∀ i : PositiveAlphabet r x.b,
      exp (interpolatedCountTilt x.a x.b v t s+τ)*positiveWeight (fun k => ‖u k‖) i < 1)
    (hInsert : ∀ j ∈ S, ∀ α : Angle, ‖complexCountInsertion x.a x.b p u
      ((exp (interpolatedCountTilt x.a x.b v t s+τ):ℂ)*fourier 1 α) j 0‖ ≤ M)
    (hDecay : ∀ α : Angle,
      let z := (exp (interpolatedCountTilt x.a x.b v t s+τ):ℂ)*fourier 1 α
      ‖Complex.exp ((1-t)*complexPositiveCountPressure x.a u z+t*complexPositiveCountPressure x.b u z)‖ ≤
        exp (mixedColorPressure x t (fun k => ‖u k‖) (interpolatedCountTilt x.a x.b v t s+τ)-D)) :
    let ξ := interpolatedCountTilt x.a x.b v t s
    (∑ j ∈ S, ‖axisMixInsertionValue x j t (u 0) * MvPolynomial.eval₂Hom Complex.ofRealHom u
        (mixedColorCoeff x j t) + axisMixValue x j t (u 0) * MvPolynomial.eval₂Hom Complex.ofRealHom u
        (mixedColorDerivative x j t)‖) ≤
      S.card*M*exp (mixedAxisPressure x v t s-s*ξ + mixedColorPressure x t (fun k => ‖u k‖) (ξ+τ)-D-τ*m) := by
  dsimp only
  let ξ := interpolatedCountTilt x.a x.b v t s
  let z : ℂ := exp (ξ+τ)
  let A := mixedAxisPressure x v t s
  let C := mixedColorPressure x t (fun k => ‖u k‖) (ξ+τ)-D
  have hconv {d : ℕ} (hd : ∀ i : PositiveAlphabet r d,
      exp (ξ+τ)*positiveWeight (fun k => ‖u k‖) i < 1) (i : PositiveAlphabet r d) :
      ‖z*positiveWeight u i‖ < 1 := by
    simpa only [z,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
      positiveWeight,norm_prod,norm_pow] using hd i
  let T (j : ℕ) :=
    axisMixInsertionValue x j t (u 0) * MvPolynomial.eval₂Hom Complex.ofRealHom u (mixedColorCoeff x j t) +
      axisMixValue x j t (u 0) * MvPolynomial.eval₂Hom Complex.ofRealHom u (mixedColorDerivative x j t)
  change (∑ j ∈ S, ‖T j‖) ≤ _
  calc
    _ ≤ ∑ _j ∈ S, M*exp (A-s*ξ+C-τ*m) := by
      apply sum_le_sum
      intro j hj
      have J := hS j hj
      let F (α : Angle) := Complex.exp ((1-t)*complexPositiveCountPressure x.a u (z*fourier 1 α) +
        t*complexPositiveCountPressure x.b u (z*fourier 1 α)) *
        complexCountInsertion x.a x.b p u (z*fourier 1 α) j 0 * fourier (-(j:ℤ)) α
      have H : -(z^j*T j) = axisMixValue x j t (u 0) *
          ∫ α : Angle, F α ∂AddCircle.haarAddCircle :=
        mixedTerm_negativeInsertion_eq_countIntegral x p u hpu z t j J.1 J.2.1 (hconv h₀) (hconv h₁)
      have hF (α : Angle) : ‖F α‖ ≤ exp C * M := by
        have hphase : ‖(fourier (-(j:ℤ)) α:ℂ)‖ = 1 := Circle.norm_coe _
        simp only [F,norm_mul,hphase,mul_one]
        exact mul_le_mul (hDecay α) (hInsert j hj α)
          (norm_nonneg _) (exp_pos _).le
      have hInt := norm_integral_le_of_norm_le_const (μ:=AddCircle.haarAddCircle)
        (ae_of_all _ hF)
      rw [probReal_univ,mul_one] at hInt
      have hz : ‖z^j‖ = exp ((ξ+τ)*j) := by
        rw [norm_pow]
        simp only [z,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
        rw [← exp_nat_mul,mul_comm]
      have hAbs := congrArg norm H
      rw [norm_neg,norm_mul,hz,norm_mul] at hAbs
      have hT : ‖T j‖ = (‖axisMixValue x j t (u 0)‖ * ‖∫ α : Angle, F α ∂AddCircle.haarAddCircle‖) /
          exp ((ξ+τ)*j) := (eq_div_iff (exp_pos _).ne').2 (by simpa only [mul_comm ‖T j‖] using hAbs)
      have htang := norm_axisMixValue_le_tangent x hv ht ht' hsa hsb hu j J.1 J.2.1
      have hm := mul_le_mul htang hInt (norm_nonneg _) (exp_pos _).le
      change _ ≤ exp (A+((j:ℝ)-s)*ξ)* (exp C*M) at hm
      rw [← mul_assoc,← exp_add,mul_comm _ M] at hm
      have hp : (‖axisMixValue x j t (u 0)‖ * ‖∫ α : Angle, F α ∂AddCircle.haarAddCircle‖) /
          exp ((ξ+τ)*j) ≤ M*exp (A-s*ξ+C-τ*m) := by
        refine (div_le_div_of_nonneg_right hm (exp_pos _).le).trans ?_
        rw [mul_div_assoc,← exp_sub]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [J.2.2])) hM
      exact hT.le.trans hp
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,mul_assoc]
      simp only [A,C,ξ,sub_eq_add_neg,add_assoc]

/-- Finite selected tails of the differentiated interpolation retain
the same count-tilt exponent, with a factor for the logarithmic insertion. -/
theorem sum_norm_mixedTermInsertions_tilt_le {r : ℕ} (x : Configuration r)
    (p : ℂ) (u : Fin (r+2) → ℂ) {v t s τ m M : ℝ}
    (hv : v < 0) (hu : ‖u 0‖ = exp v) (hpu : u 0 = Complex.exp p) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hsa : s < (x.a:ℝ)+1) (hsb : s < (x.b:ℝ)+1)
    (S : Finset ℕ) (hS : ∀ j ∈ S, j ≤ x.a ∧ j ≤ x.b ∧ τ*m ≤ τ*j) (hM : 0 ≤ M)
    (h₀ : ∀ i : PositiveAlphabet r x.a,
      exp (interpolatedCountTilt x.a x.b v t s+τ)*positiveWeight (fun k => ‖u k‖) i < 1)
    (h₁ : ∀ i : PositiveAlphabet r x.b,
      exp (interpolatedCountTilt x.a x.b v t s+τ)*positiveWeight (fun k => ‖u k‖) i < 1)
    (hInsert : ∀ j ∈ S, ∀ α : Angle, ‖complexCountInsertion x.a x.b p u
      ((exp (interpolatedCountTilt x.a x.b v t s+τ):ℂ)*fourier 1 α) j 0‖ ≤ M) :
    let ξ := interpolatedCountTilt x.a x.b v t s
    (∑ j ∈ S, ‖axisMixInsertionValue x j t (u 0) * MvPolynomial.eval₂Hom Complex.ofRealHom u
        (mixedColorCoeff x j t) + axisMixValue x j t (u 0) * MvPolynomial.eval₂Hom Complex.ofRealHom u
        (mixedColorDerivative x j t)‖) ≤
      S.card*M*exp (mixedAxisPressure x v t s-s*ξ + mixedColorPressure x t (fun k => ‖u k‖) (ξ+τ)-τ*m) := by
  simpa only [sub_zero] using sum_norm_mixedTermInsertions_tilt_damping_le (D:=0) x p u hv hu hpu
    ht ht' hsa hsb S hS hM h₀ h₁ hInsert (fun α => by
      simp only [sub_zero]
      exact norm_mixedColorExp_le x u t _ ht ht' α h₀ h₁)

end
end Foulkes.FixedScale.Transition
