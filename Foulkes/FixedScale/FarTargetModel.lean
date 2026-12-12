import Foulkes.FixedScale.FarTarget
import Foulkes.FixedScale.FourierSaddleLower

open Filter Topology MeasureTheory Foulkes.Finite

namespace Foulkes.FixedScale

/-- The remaining lower-saddle input is a model for the actual joint
Fourier integral, with control of its mass after the L¹ error. -/
structure FarEulerModelBounds {r : ℕ} (s : CaseSequence r) where
  u : ℕ → ℝ
  v : ℕ → Fin (r + 3) → ℝ
  pressure : ℕ → ℝ
  prefactor : ℕ → ℝ
  model : ℕ → ((Fin (r + 3) → Angle) × Angle) → ℝ
  spatialBound : ℝ
  countBound : ℝ
  prefactorBound : ℝ
  spatialBound_nonneg : 0 ≤ spatialBound
  countBound_nonneg : 0 ≤ countBound
  prefactorBound_nonneg : 0 ≤ prefactorBound
  bounds : ∀ᶠ n in atTop,
    u n + Real.log ((s n).box / (s n).a) ≤ countBound ∧
    0 ≤ pressure n ∧ 0 < prefactor n ∧
    -prefactorBound * Real.log (s n).a ≤ Real.log (prefactor n) ∧
    (∀ i, v n i ≤ spatialBound / (s n).a) ∧
    (∀ α : InnerWeights (r + 3) (s n).a,
      Real.exp (u n) * (∏ i, (Real.exp (v n i)) ^ α.val i) < 1) ∧
    Integrable (model n) (eulerWeylMeasure (r + 3)) ∧
    prefactor n * Real.exp (pressure n) ≤
      (∫ z, model n z ∂eulerWeylMeasure (r + 3)) -
        ∫ z, ‖eulerWeylIntegrand (s n).b (s n).a (s n).rows
          (fun i ↦ (Real.exp (v n i) : ℂ)) (Real.exp (u n) : ℂ) z - (model n z : ℂ)‖
          ∂eulerWeylMeasure (r + 3)

noncomputable def FarEulerModelBounds.to_target_saddle {r : ℕ} {s : CaseSequence r}
    (h : FarEulerModelBounds s) (hb : UpperBound (fun n ↦ (s n).b) (fun n ↦ (s n).a)) :
    FarTargetSaddleBounds Configuration.targetMultiplicity s := by
  classical
  let C := hb.choose
  have hC := hb.choose_spec.2
  refine {
    spatialLog := h.v
    shiftedWeight := fun n i ↦ ((s n).rows i : ℝ) + weightStaircase (r + 3) i
    countLog := h.u
    pressure := h.pressure
    prefactor := h.prefactor
    spatialBound := h.spatialBound
    weightBound := C + ((r : ℝ) + 3)^2
    countBound := h.countBound
    prefactorBound := h.prefactorBound
    spatialBound_nonneg := h.spatialBound_nonneg
    countBound_nonneg := h.countBound_nonneg
    prefactorBound_nonneg := h.prefactorBound_nonneg
    bounds := ?_ }
  filter_upwards [h.bounds, hC] with n hn hb'
  obtain ⟨hu, hP, hp, hp', hv, hconv, hInt, he⟩ := hn
  refine ⟨hu,hP,hp,hp',fun i ↦ ⟨by positivity,hv i⟩, ?_, ?_⟩
  · have hsum : (∑ i, ((s n).rows i : ℝ)) = ((s n).a : ℝ) * (s n).b := by
      exact_mod_cast (s n).size
    have hstair : (∑ i : Fin (r+3), (weightStaircase (r + 3) i : ℝ)) ≤ ((r : ℝ) + 3)^2 := by
      calc
        _ ≤ ∑ _i : Fin (r+3), ((r : ℝ) + 3) :=
          Finset.sum_le_sum fun i _ ↦ by
            exact_mod_cast (show weightStaircase (r + 3) i ≤ r+3 by unfold weightStaircase; omega)
        _ = _ := by simp [pow_two]; ring
    have ha₁ : (1 : ℝ) ≤ (s n).a := by
      exact_mod_cast (show 1 ≤ (s n).a by have := (s n).a_ge_two; omega)
    have ha₂ : 1 ≤ ((s n).a : ℝ)^2 := one_le_pow₀ ha₁
    rw [Finset.sum_add_distrib, hsum]
    nlinarith only [hstair, mul_le_mul_of_nonneg_left hb' (s n).a_pos.le,
      mul_le_mul_of_nonneg_left ha₂ (sq_nonneg ((r : ℝ)+3))]
  · simpa only [Nat.cast_add, Configuration.targetMultiplicity] using
      schurMultiplicity_lower_of_centered_euler_model (s n).b (s n).a (s n).rows
        (h.v n) (h.u n) (h.prefactor n) (h.pressure n) hconv hInt he

theorem targetMultiplicity_farTargetLogInput_of_models {r : ℕ}
    (h : ∀ s : CaseSequence r, Tendsto (fun n ↦ (s n).a) atTop atTop →
      Tendsto (fun n ↦ (s n).box / (s n).a) atTop atTop →
      UpperBound (fun n ↦ (s n).b) (fun n ↦ (s n).a) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (FarEulerModelBounds (s ∘ φ))) :
    FarTargetLogInput (r := r) Configuration.targetMultiplicity := by
  apply farTargetLogInput_of_saddles
  intro s ha hbox hb
  obtain ⟨φ,hφ,⟨hm⟩⟩ := h s ha hbox hb
  exact ⟨φ,hφ,⟨hm.to_target_saddle (hb.comp hφ.tendsto_atTop)⟩⟩

end Foulkes.FixedScale
