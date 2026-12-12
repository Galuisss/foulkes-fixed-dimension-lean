import Foulkes.FixedScale.Walls.Permute

namespace Foulkes.FixedScale.LargeBox
open Filter Topology Equiv Finset Real Walls MeasureTheory
noncomputable section
local instance : Fact (0 < (2 : ℝ) * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
variable {k : ℕ} (d : ℕ) (σ : Perm (Fin (k+1)))

def relabel (θ : Torus k) : Torus k × Angle :=
  ((insertPhase θ).1 ∘ σ,(insertPhase θ).2)

theorem continuous_relabel : Continuous (relabel σ) :=
  Continuous.prodMk (continuous_pi fun i =>
    (continuous_apply (σ i)).comp continuous_insert.fst) continuous_insert.snd

def changeAnchor : Torus k →+ Torus k where
  toFun := quotientPhase k d ∘ relabel σ
  map_zero' := by
    have he : relabel σ 0 = 0 := by
      apply Prod.ext
      · funext i
        change (insertPhase 0).1 (σ i) = 0
        cases (σ i) using Fin.cases <;> simp [insertPhase]
      · rfl
    rw [Function.comp_apply,he,map_zero]
  map_add' θ η := by
    have he : relabel σ (θ+η) = relabel σ θ + relabel σ η := by
      apply Prod.ext
      · funext i
        change (insertPhase (θ+η)).1 (σ i) = (insertPhase θ).1 (σ i) + (insertPhase η).1 (σ i)
        cases (σ i) using Fin.cases <;> simp [insertPhase]
      · rfl
    rw [Function.comp_apply,he,map_add]; rfl

theorem changeAnchor_apply (θ : Torus k) :
    insertPhase (changeAnchor d σ θ) =
      (fun i => (relabel σ θ).1 i - (relabel σ θ).1 0,
        (relabel σ θ).2 + d • (relabel σ θ).1 0) := by
  apply Prod.ext
  · funext i
    cases i using Fin.cases <;> simp [changeAnchor,insertPhase,quotientPhase]
  · rfl

theorem changeAnchor_inv (θ : Torus k) :
    changeAnchor d σ (changeAnchor d σ.symm θ) = θ := by
  have h₁ (i) : (relabel σ (changeAnchor d σ.symm θ)).1 i =
      (insertPhase θ).1 i - (relabel σ.symm θ).1 0 := by
    change (insertPhase (changeAnchor d σ.symm θ)).1 (σ i) = _
    rw [changeAnchor_apply]
    simp only [relabel,Function.comp_apply,symm_apply_apply]
  have h₂ : (relabel σ (changeAnchor d σ.symm θ)).2 =
      θ 0 + d • (relabel σ.symm θ).1 0 := by
    change (insertPhase (changeAnchor d σ.symm θ)).2 = _
    rw [changeAnchor_apply]; rfl
  change quotientPhase k d _ = _
  funext i
  cases i using Fin.cases with
  | zero => simp [quotientPhase,h₁,h₂,insertPhase]
  | succ i => simp [quotientPhase,h₁,insertPhase]

theorem changeAnchor_continuous : Continuous (changeAnchor d σ) :=
  quotient_cont.comp (continuous_relabel σ)

theorem anchor_integral (f : Torus k → ℂ) (hf : Continuous f) :
    (∫ θ, f (changeAnchor d σ θ) ∂angularHaar (Fin (k+1))) =
      ∫ θ,f θ ∂angularHaar (Fin (k+1)) := by
  let μ := angularHaar (Fin (k+1))
  have hc := changeAnchor_continuous d σ
  have hs : Function.Surjective (changeAnchor d σ) := fun θ =>
    ⟨_,changeAnchor_inv d σ θ⟩
  have : IsProbabilityMeasure μ := by unfold μ angularHaar; infer_instance
  have : μ.IsAddHaarMeasure := by unfold μ angularHaar; infer_instance
  have : (μ.map (changeAnchor d σ)).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure μ _ hc hs
  have : IsProbabilityMeasure (μ.map (changeAnchor d σ)) := ⟨by
    rw [Measure.map_apply hc.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  rw [← integral_map (μ:=μ) hc.aemeasurable hf.aestronglyMeasurable,
    Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure (μ.map (changeAnchor d σ)) μ]

end
end Foulkes.FixedScale.LargeBox
