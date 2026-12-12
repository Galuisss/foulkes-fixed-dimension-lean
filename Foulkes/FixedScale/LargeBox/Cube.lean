import Foulkes.FixedScale.LargeBox.Rotation
import Foulkes.FixedScale.LargeBox.Inversion

namespace Foulkes.FixedScale.LargeBox
open MeasureTheory Foulkes.Finite Finset Real
noncomputable section
local instance : Fact (0 < (2 : ℝ) * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

def cube (k : ℕ) := Set.univ.pi fun _ : Fin k => Set.Ioc (-π) π
def angles {k : ℕ} (v : Fin k → ℝ) (i : Fin k) : Angle := v i

theorem cube_haar (k : ℕ) :
    (volume.restrict (cube k)).map angles =
      (ENNReal.ofReal (2*π))^k • angularHaar (Fin k) := by
  have hmap : MeasurePreserving angles (volume.restrict (cube k)) volume := by
    have h := measurePreserving_pi (ι:=Fin k) (α:=fun _ => ℝ) (β:=fun _ => Angle)
      _ _ (fun _ => AddCircle.measurePreserving_mk (2*π) (-π))
    rw [show -π+2*π=π by ring] at h
    rw [cube,show (volume : Measure (Fin k → ℝ)) = Measure.pi (fun _ => volume) from rfl,
      Measure.restrict_pi_pi]
    exact h
  rw [hmap.map_eq]
  change Measure.pi (fun _ : Fin k => (volume : Measure Angle)) = _
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply,angularHaar,Measure.pi_pi]
  simp only [AddCircle.volume_eq_smul_haarAddCircle,Measure.smul_apply,smul_eq_mul,
    prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

theorem continuous_angles (k : ℕ) : Continuous (angles (k:=k)) :=
  continuous_pi fun i => (AddCircle.continuous_mk' _).comp (continuous_apply i)

theorem integral_cube {k : ℕ} (f : (Fin k → Angle) → ℂ) (hf : Continuous f) :
    (∫ v in cube k, f (angles v)) = ((2*π)^k : ℝ) • (∫ θ, f θ ∂angularHaar (Fin k)) := by
  rw [← integral_map (continuous_angles k).aemeasurable hf.aestronglyMeasurable,
    cube_haar,integral_smul_measure,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity)]

namespace Saddle
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d)

def physicalIntegrand (v : Fin (r+3) → ℝ) :=
  eulerWeylIntegrand n d x.rows (fun i => (z.radius.y i:ℂ)) (z.radius.t:ℂ) (insertPhase (angles v))

theorem convergence (α : InnerWeights (r+3) d) :
    ‖(z.radius.t:ℂ)‖ * (∏ i, ‖(z.radius.y i:ℂ)‖ ^ α.val i) < 1 := by
  have he := exp_lt_one_iff.mpr (z.eqs.2.1 α)
  rw [exp_weight] at he
  simp only [Complex.norm_real,norm_eq_abs,abs_of_pos (z.pos _),
    abs_of_pos (show 0 < z.radius.t from exp_pos _)]
  exact he

theorem integral_physical :
    (∫ v in cube (r+3), z.physicalIntegrand v) = ((2*π)^(r+3):ℝ) • z.integral := by
  have hc := continuous_eulerWeylIntegrand n d x.rows _ _ z.convergence
  rw [integral,quotient_integral _ (x.size.trans z.mult.symm) _ _ z.convergence]
  exact integral_cube _ (hc.comp continuous_insert)

end Saddle
end
end Foulkes.FixedScale.LargeBox
