import Foulkes.Transition.EmptyStationaryPoint
import Foulkes.Transition.CountProfileHessian
import Foulkes.Transition.SaddleByMinimization

namespace Foulkes.FixedScale.Transition

open Finset Real Set ContinuousLinearMap Filter
open scoped BigOperators
noncomputable section

private def coordinateScaling {k : ℕ} (rowScale : Fin k → ℝ) : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi (fun i => rowScale i • ContinuousLinearMap.proj i)

@[simp] private theorem coordinateScaling_apply {k : ℕ} (rowScale u : Fin k → ℝ) (i : Fin k) :
    coordinateScaling rowScale u i = rowScale i * u i := by simp [coordinateScaling]

private theorem coordinateScaling_surjective {k : ℕ} (rowScale : Fin k → ℝ) (h : ∀ i, rowScale i ≠ 0) :
    Function.Surjective (coordinateScaling rowScale) := by
  intro u
  refine ⟨fun i => (rowScale i)⁻¹*u i,funext fun i => ?_⟩
  simp only [coordinateScaling_apply,← mul_assoc,mul_inv_cancel₀ (h i),one_mul]

/-- Spatial coordinates measured in units of the reference widths. -/
def emptyStationaryChart {r : ℕ} (b h : Fin (r+2) → ℝ) (v : Fin (r+2) → ℝ) : Fin (r+2) → ℝ :=
  fun i => b i+v i/h i

/-- Row-normalized exact mixed load residual. -/
def emptyStationaryResidual {r : ℕ} (x : Configuration r) (t J : ℝ)
    (L b h rowScale : Fin (r+2) → ℝ) (v : Fin (r+2) → ℝ) : Fin (r+2) → ℝ :=
  fun i => (profiledSpatialLoad x t J (emptyStationaryChart b h v) i-L i)/rowScale i

/-- An interior exact mixed saddle follows from a strict least-squares
boundary comparison on a chart with coordinatewise reference scaling. -/
theorem exists_emptyCountStationary_of_boundary {r : ℕ} (x : Configuration r)
    {t J ρ : ℝ} (ht : t ∈ Set.Icc 0 1) (hJ : 0 ≤ J) (hJa : J ≤ x.a) (hρ : 0 < ρ)
    (L b h rowScale : Fin (r+2) → ℝ) (hh : ∀ i, 0 < h i) (hScale : ∀ i, 0 < rowScale i)
    (hregion : ∀ v : Fin (r+2) → ℝ, ‖v‖ ≤ ρ →
      let w := emptyStationaryChart b h v
      (∀ i, w i < 0) ∧ interpolatedCountMean x.a x.b (fun k => exp (w k)) t 0 < J)
    (hboundary : let F := emptyStationaryResidual x t J L b h rowScale
      ∀ v, ‖v‖ = ρ → (∑ i, (F 0 i)^2) < ∑ i, (F v i)^2) :
    ∃ z : EmptyCountStationary x t J L, ∀ i, |(z.w i-b i)*h i| < ρ := by
  let E := Fin (r+2) → ℝ
  let D := coordinateScaling (fun i => (h i)⁻¹)
  let D' := coordinateScaling (fun i => (rowScale i)⁻¹)
  let F := emptyStationaryResidual x t J L b h rowScale
  have hchart : emptyStationaryChart b h = fun v => b+D v := by
    funext v i
    simp only [emptyStationaryChart,Pi.add_apply,D,coordinateScaling_apply,div_eq_inv_mul]
  have hF : F = fun v => D' (profiledSpatialLoad x t J (emptyStationaryChart b h v)-L) := by
    funext v i
    simp only [F,D',emptyStationaryResidual,Pi.sub_apply,coordinateScaling_apply,div_eq_inv_mul]
  have hdiff (v : E) (hv : ‖v‖ ≤ ρ) : ∃ A : E →L[ℝ] E, HasFDerivAt F A v ∧ Function.Surjective A := by
    obtain ⟨A,hA,hAs⟩ := exists_hasFDerivAt_profiledSpatialLoad_surjective x ht hJ hJa _
      (hregion v hv).1 (hregion v hv).2
    have hc : HasFDerivAt (emptyStationaryChart b h) D v := by
      rw [hchart]
      exact D.hasFDerivAt.const_add b
    refine ⟨D'.comp (A.comp D),?_,?_⟩
    · rw [hF]
      exact D'.hasFDerivAt.comp v ((hA.comp v hc).sub_const L)
    · exact (coordinateScaling_surjective _ fun i => inv_ne_zero (hScale i).ne').comp
        (hAs.comp (coordinateScaling_surjective _ fun i => inv_ne_zero (hh i).ne'))
  have hD (v : E) (hv : v ∈ Metric.closedBall (0:E) ρ) : HasFDerivAt F (fderiv ℝ F v) v ∧
      Function.Surjective (fderiv ℝ F v) := by
    obtain ⟨A,hA,hAs⟩ := hdiff v (by simpa only [Metric.mem_closedBall,dist_zero_right] using hv)
    rw [hA.fderiv]
    exact ⟨hA,hAs⟩
  obtain ⟨v,hv,hroot⟩ := exists_zero_of_boundary_residual F (fderiv ℝ F) 0 hρ
    (fun v hv => (hD v hv).1) (fun v hv => (hD v (Metric.ball_subset_closedBall hv)).2)
    (fun v hv => hboundary v (by simpa only [Metric.mem_sphere,dist_zero_right] using hv))
  have hv' : ‖v‖ < ρ := by simpa only [Metric.mem_ball,dist_zero_right] using hv
  let w := emptyStationaryChart b h v
  let s := countProfileCenter x.a x.b t J w
  have hp := countProfileCenter_spec x.a_le_b ((by decide : 1 ≤ 2).trans x.a_ge_two) ht hJ
    (by linarith only [hJa]) w (hregion v hv'.le).1 (hregion v hv'.le).2
  have hl (i : Fin (r+2)) : mixedSpatialLoad x t s (interpolatedCountTilt x.a x.b (w 0) t s) w i = L i := by
    have he := congrFun hroot i
    change (mixedSpatialLoad x t s (interpolatedCountTilt x.a x.b (w 0) t s) w i-L i)/rowScale i = 0 at he
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (hScale i).ne')
  refine ⟨⟨w,s,(hregion v hv'.le).1,hp.1,sub_eq_zero.mp hp.2,hl⟩,fun i => ?_⟩
  change |(b i+v i/h i-b i)*h i| < ρ
  rw [add_sub_cancel_left,div_mul_cancel₀ _ (hh i).ne',← Real.norm_eq_abs]
  exact (norm_le_pi_norm v i).trans_lt hv'

end
end Foulkes.FixedScale.Transition
