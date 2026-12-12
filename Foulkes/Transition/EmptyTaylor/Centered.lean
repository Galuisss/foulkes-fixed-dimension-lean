import Foulkes.Transition.EmptyTaylor.Tilt

namespace Foulkes.FixedScale.Transition.EmptyTaylor

open Finset Real
noncomputable section

variable {r : ℕ}

theorem hasDerivAt_numerator_zero {p s : ℂ} (hp : p.re < 0) (d n : ℕ)
    (hsmall : atomBound p s n 0 ≤ 1/2) :
    HasDerivAt (fun u => axisNumeratorAt p d n 0 (s+u)) (complexAxisTilt d n p s) 0 := by
  rw [complexAxisTilt_eq_sum,mul_sum]
  simp only [axisNumeratorAt,Complex.ofReal_zero,sub_zero]
  apply HasDerivAt.fun_sum
  intro i _
  let c : ℂ := (n:ℂ)+i+1-s
  have hnorm : ‖Complex.exp (p*c)‖ < 1 := by
    have h := numerator_atom_bound p s n i (by simp : ‖(0:ℂ)‖ ≤ 0)
    simp only [add_zero] at h
    exact (h.trans ((mul_le_of_le_one_right (exp_pos _).le
      (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr hp.le))).trans hsmall)).trans_lt one_half_lt_one
  have ha : HasDerivAt (fun u : ℂ => p*(c-u)) (-p) 0 := by
    simpa only [id_eq,mul_neg,mul_one] using
      HasDerivAt.const_mul p (HasDerivAt.const_sub c (hasDerivAt_id (0:ℂ)))
  have hlog := HasDerivAt.clog (HasDerivAt.const_sub 1 ha.cexp)
    (show 1-Complex.exp (p*(c-0)) ∈ Complex.slitPlane from by
      simp only [sub_zero]
      exact Complex.mem_slitPlane_of_norm_lt_one (z:=-Complex.exp (p*c)) (by rwa [norm_neg]))
  have he (u : ℂ) : (n:ℂ)+i+1-(s+u) = c-u := by unfold c; ring
  simp only [he]
  convert hlog using 1
  simp only [sub_zero]
  ring

/-- The two Gaussian-binomial numerators, with the count variable
translated to the actual complex center. -/
def mixedNumerator (x : Configuration r) (p s : ℂ) (t : ℝ) (u : ℂ) : ℂ :=
  (1-(t:ℂ))*axisNumeratorAt p x.a x.b 0 (s+u) +
    (t:ℂ)*axisNumeratorAt p x.b x.a 0 (s+u)

theorem axisPressure_sub (x : Configuration r) (p s : ℂ) (t : ℝ) (u : ℂ) :
    axisPressure x p (s+u) t-axisPressure x p s t =
      mixedNumerator x p s t u-mixedNumerator x p s t 0 := by
  simp only [axisPressure,complexMixedAxisPressure,axisLogComplex,mixedNumerator,add_zero]
  ring

theorem mixedNumerator_disk_bound (x : Configuration r) {p s : ℂ} (hp : p.re < 0) {t R : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hsmall : atomBound p s x.a R ≤ 1/2) :
    DifferentiableOn ℂ (mixedNumerator x p s t) (Metric.closedBall 0 R) ∧
    ∀ u ∈ Metric.closedBall (0:ℂ) R, ‖mixedNumerator x p s t u‖ ≤
      (3/2)*atomBound p s x.a R/(1-exp p.re) := by
  have hW := atomBound_mono_degree hp.le s x.a_le_b R
  have hb := hW.trans hsmall
  have h₀ := numerator_holomorphic hp s x.a x.b hb
  have h₁ := numerator_holomorphic hp s x.b x.a hsmall
  refine ⟨((differentiableOn_const _).mul h₀).add ((differentiableOn_const _).mul h₁),?_⟩
  intro u hu
  have hU : ‖u‖ ≤ R := by simpa using hu
  have h₀ := (numerator_norm_le_infinite hp s x.a x.b hb hU).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by norm_num))
      (sub_pos.mpr (exp_lt_one_iff.mpr hp)).le)
  have h₁ := numerator_norm_le_infinite hp s x.b x.a hsmall hU
  have ht0 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  unfold mixedNumerator
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht0,abs_of_nonneg ht.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₀ ht0)
    (mul_le_mul_of_nonneg_left h₁ ht.1)).trans_eq (by ring)

theorem mixedNumerator_hasDerivAt_zero (x : Configuration r) {p s : ℂ} (hp : p.re < 0)
    (t : ℝ) (hsmall : atomBound p s x.a 0 ≤ 1/2) :
    HasDerivAt (mixedNumerator x p s t) (EmptyComplex.tilt x.a x.b t p s) 0 := by
  have h0 := hasDerivAt_numerator_zero hp x.a x.b
    ((atomBound_mono_degree hp.le s x.a_le_b 0).trans hsmall)
  have h1 := hasDerivAt_numerator_zero hp x.b x.a hsmall
  exact (h0.const_mul _).add (h1.const_mul _)

theorem axisPressure_hasDerivAt_zero (x : Configuration r) {p s : ℂ} (hp : p.re < 0)
    (t : ℝ) (hsmall : atomBound p s x.a 0 ≤ 1/2) :
    HasDerivAt (fun u => axisPressure x p (s+u) t) (EmptyComplex.tilt x.a x.b t p s) 0 := by
  have h := (mixedNumerator_hasDerivAt_zero x hp t hsmall).add_const
    (axisPressure x p s t-mixedNumerator x p s t 0)
  convert h using 1
  funext u
  linear_combination axisPressure_sub x p s t u

/-- The constant numerator contribution cancels. The only linear
term left in the exponent is the change in the exact tilt. -/
theorem multiplier_disk_bound (x : Configuration r) {p s ξ : ℂ} (hp : p.re < 0)
    {t A R : ℝ} (ht : t ∈ Set.Icc 0 1) (hA : 0 < A) (hRA : R ≤ A/2)
    (hsmall : atomBound p s x.a A ≤ 1/2) :
    let E := (3*atomBound p s x.a A/(1-exp p.re))*(R/A)^2 +
      ‖EmptyComplex.tilt x.a x.b t p s-ξ‖*R
    DifferentiableOn ℂ (multiplier x p s ξ t) (Metric.closedBall 0 R) ∧
    ∀ u ∈ Metric.closedBall (0:ℂ) R, ‖multiplier x p s ξ t u‖ ≤ exp E := by
  dsimp only
  obtain ⟨hf,hM⟩ := mixedNumerator_disk_bound x hp ht hsmall
  let F := mixedNumerator x p s t
  have hξ : DifferentiableOn ℂ (fun u : ℂ => ξ*u) (Metric.closedBall 0 R) := by fun_prop
  have hF : DifferentiableOn ℂ F (Metric.closedBall 0 R) :=
    hf.mono (Metric.closedBall_subset_closedBall (hRA.trans (by linarith only [hA])))
  have hsmall₀ : atomBound p s x.a 0 ≤ 1/2 := by
    refine (exp_le_exp.mpr ?_).trans hsmall
    linarith only [mul_nonneg (norm_nonneg p) hA.le]
  have hDer := (mixedNumerator_hasDerivAt_zero x hp t hsmall₀).deriv
  have heq : multiplier x p s ξ t = fun u => Complex.exp (F u-F 0-ξ*u) := by
    funext u
    rw [multiplier,axisPressure_sub x p s t u]
  rw [heq]
  refine ⟨Complex.differentiable_exp.comp_differentiableOn ((hF.sub (differentiableOn_const _)).sub hξ),?_⟩
  intro u hu
  have hU : ‖u‖ ≤ R := by simpa using hu
  have hR : 0 ≤ R := (norm_nonneg _).trans hU
  have h := norm_sub_countTaylor_le hA hf (fun v hv => hM v (Metric.sphere_subset_closedBall hv))
    (hU.trans hRA) 1
  rw [countTaylor_one,hDer] at h
  have he : F u-F 0-ξ*u =
      (F u-(F 0+EmptyComplex.tilt x.a x.b t p s*u)) +
        (EmptyComplex.tilt x.a x.b t p s-ξ)*u := by ring
  change ‖Complex.exp (F u-F 0-ξ*u)‖ ≤ _
  rw [Complex.norm_exp]
  apply exp_le_exp.mpr
  refine (Complex.re_le_norm _).trans ?_
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have hpow := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hA.le)
    (div_le_div_of_nonneg_right hU hA.le) 2
  have hC : 0 ≤ 2*((3/2)*atomBound p s x.a A/(1-exp p.re)) :=
    mul_nonneg (by norm_num) (div_nonneg (by unfold atomBound; positivity) (sub_pos.mpr (exp_lt_one_iff.mpr hp)).le)
  exact (add_le_add (h.trans (mul_le_mul_of_nonneg_left hpow hC))
    (mul_le_mul_of_nonneg_left hU (norm_nonneg _))).trans_eq (by ring)

end
end Foulkes.FixedScale.Transition.EmptyTaylor
