import Foulkes.FixedScale.RealSaddle
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Banach

namespace Foulkes.FixedScale.Transition

open Finset Real Filter Topology Foulkes.Finite ContinuousLinearMap
open scoped BigOperators Classical
noncomputable section

/-- A color parameter as a continuous linear map on the pure-color
logarithmic coordinates. -/
def colorLinear {r d : ℕ} (α : InnerWeights r d) : (Fin r → ℝ) →L[ℝ] ℝ :=
  ∑ i, ((α.val i:ℝ)/d) • ContinuousLinearMap.proj i

@[simp] theorem colorLinear_apply {r d : ℕ} (α : InnerWeights r d) (z : Fin r → ℝ) :
    colorLinear α z = colorLogParameter α z := by
  simp only [colorLinear,_root_.sum_apply,smul_apply,proj_apply,smul_eq_mul,
    colorLogParameter,Finset.sum_div,div_mul_eq_mul_div]

/-- The genuine Fréchet derivative of the finite Euler load. -/
def eulerLoadHessian {r : ℕ} (d : ℕ) (z : Fin r → ℝ) : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) :=
  ContinuousLinearMap.pi fun i => ∑ α : InnerWeights r d,
    (((α.val i:ℝ)/d)*binaryCurvature (colorLogParameter α z)) • colorLinear α

theorem pureEulerLoad_hasFDerivAt {r d : ℕ} (hd : 0 < d) {z : Fin r → ℝ}
    (hz : ∀ i, z i < 0) : HasFDerivAt (pureEulerLoad d) (eulerLoadHessian d z) z := by
  rw [eulerLoadHessian]
  apply hasFDerivAt_pi.mpr
  intro i
  unfold pureEulerLoad
  apply HasFDerivAt.fun_sum
  intro α _
  have harg : HasFDerivAt (colorLogParameter α) (colorLinear α) z := by
    rw [← funext (colorLinear_apply α)]
    exact (colorLinear α).hasFDerivAt
  have h := (hasDerivAt_binaryDensity (colorLogParameter_neg hd hz α)).comp_hasFDerivAt z
    harg
  have H := h.const_smul ((α.val i:ℝ)/d)
  change HasFDerivAt (((α.val i:ℝ)/d) • (binaryDensity ∘ colorLogParameter α)) _ z
  simpa only [smul_smul] using H

theorem eulerLoadHessian_quadratic {r : ℕ} (d : ℕ) (z w : Fin r → ℝ) :
    (∑ i, w i * eulerLoadHessian d z w i) = pureEulerHessianQuadratic d z w := by
  simp only [eulerLoadHessian,pi_apply,_root_.sum_apply,smul_apply,smul_eq_mul,
    colorLinear_apply,pureEulerHessianQuadratic,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro α _
  calc
    _ = ∑ i, (((α.val i:ℝ)*w i)/d) * (binaryCurvature (colorLogParameter α z) *
        colorLogParameter α w) := by
        apply sum_congr rfl
        intro i _
        ring
    _ = _ := by
      rw [← sum_mul,← sum_div,← colorLogParameter]
      ring

theorem eulerLoadHessian_injective {r d : ℕ} (hd : 0 < d) {z : Fin r → ℝ}
    (hz : ∀ i, z i < 0) : Function.Injective (eulerLoadHessian d z) := by
  intro u w hw
  change eulerLoadHessian d z u = eulerLoadHessian d z w at hw
  have h := map_sub (eulerLoadHessian d z) u w
  rw [hw,sub_self] at h
  by_contra! hne
  have hpos := pureEulerHessianQuadratic_pos hd hz (sub_ne_zero.mpr hne)
  rw [← eulerLoadHessian_quadratic,h] at hpos
  simp at hpos

private theorem pureEulerLoad_contDiffAt {r d : ℕ} (hd : 0 < d) {z : Fin r → ℝ}
    (hz : ∀ i, z i < 0) {N : WithTop ℕ∞} : ContDiffAt ℝ N (pureEulerLoad d) z := by
  apply contDiffAt_pi.mpr
  intro i
  unfold pureEulerLoad
  apply ContDiffAt.sum
  intro α _
  have hlin : ContDiffAt ℝ N (colorLogParameter α) z := by
    rw [← funext (colorLinear_apply α)]
    exact (colorLinear α).contDiff.contDiffAt
  have he : ContDiffAt ℝ N (fun w => exp (colorLogParameter α w)) z :=
    (contDiff_exp.contDiffAt.comp z hlin)
  have hx : 1-exp (colorLogParameter α z) ≠ 0 :=
    (sub_pos.mpr (exp_lt_one_iff.mpr (colorLogParameter_neg hd hz α))).ne'
  have hden : ContDiffAt ℝ N (fun w => 1-exp (colorLogParameter α w)) z :=
    contDiffAt_const.sub he
  exact contDiffAt_const.mul (he.div hden hx)

/-- The real saddle is locally smooth in the prescribed load, with no
uniform separation of the count radius from one. -/
theorem exists_smooth_saddle {r d : ℕ} (hd : 0 < d) {z : Fin r → ℝ}
    (hz : ∀ i, z i < 0) {N : WithTop ℕ∞} (hN : N ≠ 0) :
    ∃ S : (Fin r → ℝ) → (Fin r → ℝ), ContDiffAt ℝ N S (pureEulerLoad d z) ∧
      S (pureEulerLoad d z) = z ∧
      ∀ᶠ load in 𝓝 (pureEulerLoad d z), (∀ i, S load i < 0) ∧ pureEulerLoad d (S load) = load := by
  let H := eulerLoadHessian d z
  have hH : Function.Injective H := eulerLoadHessian_injective hd hz
  have hsurj : Function.Surjective H :=
    (LinearMap.injective_iff_surjective (f:=H.toLinearMap)).mp hH
  let E := ContinuousLinearEquiv.ofBijective H (LinearMap.ker_eq_bot.mpr hH)
    (LinearMap.range_eq_top.mpr hsurj)
  have hdH : HasFDerivAt (pureEulerLoad d) (E : _ →L[ℝ] _) z := by
    simpa only [E,ContinuousLinearEquiv.coe_ofBijective] using pureEulerLoad_hasFDerivAt hd hz
  have hs := pureEulerLoad_contDiffAt hd hz (N:=N)
  let S := hs.localInverse hdH hN
  have hS : S (pureEulerLoad d z) = z := hs.localInverse_apply_image hdH hN
  have hSdiff : ContDiffAt ℝ N S (pureEulerLoad d z) := hs.to_localInverse hdH hN
  refine ⟨S,hSdiff,hS,?_⟩
  have hneg : ∀ᶠ load in 𝓝 (pureEulerLoad d z), ∀ i, S load i < 0 := by
    apply Filter.eventually_all.mpr
    intro i
    apply (continuous_apply i).continuousAt.comp (f:=S) hSdiff.continuousAt |>.eventually_lt
      continuousAt_const
    change S (pureEulerLoad d z) i < 0
    rw [hS]
    exact hz i
  exact hneg.and ((hs.hasStrictFDerivAt' hdH hN).eventually_right_inverse)

end
end Foulkes.FixedScale.Transition
