import Foulkes.FixedScale.EulerFourier
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace Foulkes.FixedScale.LargeBox
open MeasureTheory
noncomputable section
local instance : Fact (0 < (2 : ℝ) * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

variable {k d : ℕ}

abbrev Torus (k : ℕ) := Fin (k+1) → Angle

/-- Remove the simultaneous rotation, keeping the count angle in slot zero. -/
def quotientPhase (k d : ℕ) : Torus k × Angle →+ Torus k where
  toFun p := Fin.cons (p.2 + d • p.1 0) (fun i => p.1 i.succ - p.1 0)
  map_zero' := by
    funext i; cases i using Fin.cases <;> simp
  map_add' a b := by
    funext i; cases i using Fin.cases <;> simp [smul_add] <;> abel

def insertPhase (θ : Torus k) : Torus k × Angle :=
  (Fin.cons 0 (fun i => θ i.succ),θ 0)

theorem continuous_insert : Continuous (insertPhase (k:=k)) := by
  apply Continuous.prodMk _ (continuous_apply _)
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ i => exact continuous_apply _

theorem quotient_surj : Function.Surjective (quotientPhase k d) := by
  intro θ
  refine ⟨insertPhase θ,?_⟩
  funext i
  cases i using Fin.cases <;> simp [quotientPhase,insertPhase]

theorem quotient_cont : Continuous (quotientPhase k d) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
    exact continuous_snd.add ((continuous_nsmul d).comp ((continuous_apply 0).comp continuous_fst))
  | succ i =>
    exact ((continuous_apply i.succ).comp continuous_fst).sub ((continuous_apply 0).comp continuous_fst)

theorem quotient_map :
    (eulerWeylMeasure (k+1)).map (quotientPhase k d) = angularHaar (Fin (k+1)) := by
  let μ := eulerWeylMeasure (k+1)
  let ν := angularHaar (Fin (k+1))
  have : IsProbabilityMeasure ν := by unfold ν angularHaar; infer_instance
  have : ν.IsAddHaarMeasure := by unfold ν angularHaar; infer_instance
  have : μ.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ν AddCircle.haarAddCircle
  have : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (ν.prod AddCircle.haarAddCircle)
    infer_instance
  have ht : (μ.map (quotientPhase k d)).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure μ _ quotient_cont quotient_surj
  have : IsProbabilityMeasure (μ.map (quotientPhase k d)) := ⟨by
    rw [Measure.map_apply quotient_cont.measurable MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ ν

theorem integral_quotient (d : ℕ) (f : Torus k × Angle → ℂ) (hf : Continuous f)
    (hinv : ∀ p, f p = f (insertPhase (quotientPhase k d p))) :
    ∫ p, f p ∂eulerWeylMeasure (k+1) =
      ∫ θ, f (insertPhase θ) ∂angularHaar (Fin (k+1)) := by
  rw [← quotient_map (d:=d)]
  refine Eq.trans ?_ (integral_map (μ:=eulerWeylMeasure (k+1)) (quotient_cont (d:=d)).aemeasurable
    (hf.comp continuous_insert).aestronglyMeasurable).symm
  exact congrArg (fun g : Torus k × Angle → ℂ => ∫ p,g p ∂eulerWeylMeasure (k+1)) (funext hinv)

end
end Foulkes.FixedScale.LargeBox
