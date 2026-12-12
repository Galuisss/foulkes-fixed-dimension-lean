import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

namespace Foulkes.FixedScale.Transition.EmptyComplex

open Set Metric Filter Topology
open scoped ContDiff

/-- A holomorphic scalar contraction with a uniform interior margin has a
holomorphic branch on the entire parameter domain. -/
theorem exists_analytic_fixedPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) (F : E × ℂ → ℂ) {s : ℂ} {D : ℝ} (hD : 0 < D)
    (hA : AnalyticOnNhd ℂ F (U ×ˢ closedBall s D))
    (hC : ∀ p ∈ U, ‖F (p,s)-s‖ ≤ D/4)
    (hL : ∀ p ∈ U, ∀ w ∈ closedBall s D, ‖deriv (fun y => F (p,y)) w‖ ≤ 1/2) :
    ∃ S : E → ℂ, AnalyticOnNhd ℂ S U ∧
      ∀ p ∈ U, S p ∈ ball s D ∧ F (p,S p) = S p ∧
        ∀ w ∈ closedBall s D, F (p,w) = w → w = S p := by
  let B := closedBall s D
  have hB (p : E) (hp : p ∈ U) : LipschitzOnWith (1/2) (fun w => F (p,w)) B := by
    apply (convex_closedBall s D).lipschitzOnWith_of_nnnorm_deriv_le (𝕜:=ℂ)
    · intro w hw
      have hAffine : AnalyticAt ℂ (fun y : ℂ => (p,y)) w :=
        (analyticAt_const.prod analyticAt_id)
      exact ((hA _ ⟨hp,hw⟩).comp hAffine).differentiableAt
    · intro w hw
      exact_mod_cast hL p hp w hw
  have hMap (p : E) (hp : p ∈ U) (w : ℂ) (hw : w ∈ B) : F (p,w) ∈ ball s D := by
    have h := (hB p hp).norm_sub_le hw (mem_closedBall_self hD.le)
    rw [mem_closedBall,dist_eq_norm] at hw
    rw [mem_ball,dist_eq_norm]
    have h₁ := dist_triangle (F (p,w)) (F (p,s)) s
    simp only [dist_eq_norm] at h₁
    norm_num at h
    linarith [hC p hp]
  have hFP (p : E) (hp : p ∈ U) : ∃! w : ℂ, w ∈ B ∧ F (p,w) = w := by
    have : Nonempty B := ⟨⟨s,mem_closedBall_self hD.le⟩⟩
    have : CompleteSpace B := isClosed_closedBall.completeSpace_coe
    let f (w : B) : B := ⟨F (p,w),ball_subset_closedBall (hMap p hp w w.property)⟩
    have hf : ContractingWith (1/2) f := by
      refine ⟨by norm_num,?_⟩
      intro w y
      exact hB p hp w.property y.property
    refine ⟨hf.fixedPoint,⟨(hf.fixedPoint).property,congrArg Subtype.val hf.fixedPoint_isFixedPt⟩,?_⟩
    intro y hy
    have he : Function.IsFixedPt f ⟨y,hy.1⟩ := Subtype.ext hy.2
    exact congrArg Subtype.val (hf.fixedPoint_unique he)
  classical
  let S (p : E) : ℂ := if hp : p ∈ U then (hFP p hp).exists.choose else s
  have hS (p : E) (hp : p ∈ U) : S p ∈ B ∧ F (p,S p) = S p := by
    simpa only [S,dite_eq_left hp] using (hFP p hp).exists.choose_spec
  have hUnique (p : E) (hp : p ∈ U) (w : ℂ) (hw : w ∈ B) (he : F (p,w) = w) : w = S p :=
    (hFP p hp).unique ⟨hw,he⟩ (hS p hp)
  have hInt (p : E) (hp : p ∈ U) : S p ∈ ball s D := by
    rw [← (hS p hp).2]
    exact hMap p hp _ (hS p hp).1
  refine ⟨S,?_,fun p hp => ⟨hInt p hp,(hS p hp).2,hUnique p hp⟩⟩
  intro p hp
  let G (z : E × ℂ) : ℂ := z.2-F z
  have hG : AnalyticAt ℂ G (p,S p) := analyticAt_snd.sub (hA _ ⟨hp,(hS p hp).1⟩)
  have hG₀ : G (p,S p) = 0 := sub_eq_zero.mpr (hS p hp).2.symm
  let q := deriv (fun w => F (p,w)) (S p)
  have hq : 1-q ≠ 0 := by
    intro he
    have h := hL p hp _ (hS p hp).1
    change ‖q‖ ≤ 1/2 at h
    rw [← sub_eq_zero.mp he,norm_one] at h
    norm_num at h
  let J := fderiv ℂ G (p,S p) ∘L ContinuousLinearMap.inr ℂ E ℂ
  have hInr : HasFDerivAt (fun y : ℂ => (p,y)) (ContinuousLinearMap.inr ℂ E ℂ) (S p) := by
    simpa using ((ContinuousLinearMap.inr ℂ E ℂ).hasFDerivAt (x:=S p)).const_add (p,0)
  have hJ : HasFDerivAt (fun y : ℂ => G (p,y)) J (S p) :=
    hG.differentiableAt.hasFDerivAt.comp (S p) hInr
  have hF : DifferentiableAt ℂ (fun y : ℂ => F (p,y)) (S p) :=
    (hA _ ⟨hp,(hS p hp).1⟩).differentiableAt.comp _ hInr.differentiableAt
  have hDer : HasDerivAt (fun y : ℂ => G (p,y)) (1-q) (S p) :=
    (hasDerivAt_id (S p)).fun_sub hF.hasDerivAt
  have hinv : J.IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (1-q) hq),?_⟩
    rw [hJ.unique hDer.hasFDerivAt]
    apply ContinuousLinearMap.ext
    intro z
    simp [ContinuousLinearEquiv.unitsEquivAut_apply,smul_eq_mul]
  let H := hG.contDiffAt (n:=ω)
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  let Y := H.implicitFunction hω hinv
  have hY : AnalyticAt ℂ Y p := (H.contDiffAt_implicitFunction hω hinv).analyticAt
  have hY₀ : Y p = S p := H.implicitFunction_apply_self hω hinv
  have hYeq : ∀ᶠ v in 𝓝 p, G (v,Y v) = 0 := by
    simpa only [hG₀] using H.eventually_apply_implicitFunction hω hinv
  have hYB : ∀ᶠ v in 𝓝 p, Y v ∈ ball s D :=
    hY.continuousAt (isOpen_ball.mem_nhds (hY₀ ▸ hInt p hp))
  apply hY.congr
  filter_upwards [hU.mem_nhds hp,hYB,hYeq] with v hv hYv he
  exact hUnique v hv _ (ball_subset_closedBall hYv) (sub_eq_zero.mp he).symm

end Foulkes.FixedScale.Transition.EmptyComplex
