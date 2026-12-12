import Foulkes.Transition.EmptyLocal.SpatialInversion

namespace Foulkes.FixedScale.Transition.EmptyLocal

open MeasureTheory Real Spatial Spatial.Sample
open LargeBox (Phases cube)
open Foulkes.Finite
open scoped Classical
noncomputable section

local instance : Fact (0 < (2:ℝ)*π) := ⟨mul_pos (by norm_num) pi_pos⟩

private theorem cube_measure (k : ℕ) : volume (cube k) = ENNReal.ofReal (2*π)^k := by
  let _ : IsProbabilityMeasure (angularHaar (Fin k)) := by unfold angularHaar; infer_instance
  have h := congrArg (fun μ : Measure (Fin k → Angle) => μ Set.univ) (LargeBox.cube_haar k)
  rw [Measure.map_apply (LargeBox.continuous_angles k).measurable MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply_univ,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one] at h
  exact h

/-- A uniform physical contour bound yields the normalized spatial error
including the inverse Jacobian and the complete Weyl factor. -/
theorem norm_integral_scaledContourWith_le {r : ℕ} (x : Sample r) {N W C : ℝ}
    (hN : 0 < N) (hW : 0 < W) (F : (Fin (r+2) → ℝ) → ℂ)
    (hF : IntegrableOn F (cube (r+2))) (hb : ∀ φ ∈ cube (r+2), ‖F φ‖ ≤ C) :
    ‖∫ V, scaledContourWith x N W F V‖ ≤
      C*inversionNormalization (r:=r) false / ((x.z.scale false).det*(N*W)) := by
  have hI := integral_scaledContourWith x hN.ne' hW.ne' F hF
  rw [integral_paddedContour] at hI
  have hJ := mul_pos (x.z.scale_pos false) (mul_pos hN hW)
  have hπ := sqrt_pos.mpr pi_pos
  have hnorm := congrArg norm hI
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (x.z.scale_pos false),abs_of_pos hN,abs_of_pos hW,abs_of_pos hπ] at hnorm
  have hf : volume (cube (r+2)) < ⊤ := by
    rw [cube_measure]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have hV : volume.real (cube (r+2)) = (2*π)^(r+2) := by
    rw [Measure.real_def,cube_measure,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)]
  have hB := norm_setIntegral_le_of_norm_le_const (μ:=volume) hf hb
  rw [hV] at hB
  have hBound := mul_le_mul_of_nonneg_left hB hπ.le
  rw [hnorm] at hBound
  apply (le_div_iff₀ hJ).mpr
  unfold inversionNormalization
  simp only [Bool.false_eq_true,ite_false]
  linarith only [hBound]

/-- The complement of a measurable central region is estimated on the
physical torus, before either alternating cancellation or Poisson approximation. -/
theorem norm_integral_outerContour_le {r : ℕ} (x : Sample r) {N W C : ℝ}
    (hN : 0 < N) (hW : 0 < W) (hC : 0 ≤ C)
    (U : Set (Fin (r+2) → ℝ)) (hU : MeasurableSet U)
    (F : (Fin (r+2) → ℝ) → ℂ) (hF : IntegrableOn F (cube (r+2)))
    (hb : ∀ φ ∈ cube (r+2), φ ∉ U → ‖F φ‖ ≤ C) :
    ‖∫ V, scaledContourWith x N W (Uᶜ.indicator F) V‖ ≤
      C*inversionNormalization (r:=r) false / ((x.z.scale false).det*(N*W)) := by
  apply norm_integral_scaledContourWith_le x hN hW _ (hF.indicator hU.compl)
  intro φ hφ
  by_cases h : φ ∈ U
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h),norm_zero]
    exact hC
  · have hh : φ ∈ Uᶜ := h
    rw [Set.indicator_of_mem hh]
    exact hb φ hφ h

end
end Foulkes.FixedScale.Transition.EmptyLocal
