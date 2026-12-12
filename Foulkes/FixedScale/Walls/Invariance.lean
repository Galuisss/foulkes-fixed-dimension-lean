import Foulkes.FixedScale.Walls.Haar
import Foulkes.FixedScale.LargeBox.WeylMass

namespace Foulkes.FixedScale.LargeBox.Saddle
open Filter Topology Equiv Finset Real Walls MeasureTheory
open scoped Classical
noncomputable section
local instance : Fact (0 < (2 : ℝ) * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d)
    (σ : Perm (Fin (r+3))) {A : ℝ}

def physicalTorus (θ : Torus (r+2)) :=
  eulerWeylIntegrand n d x.rows (fun i => (z.radius.y i:ℂ)) (z.radius.t:ℂ) (insertPhase θ)

theorem continuous_physicalTorus : Continuous z.physicalTorus :=
  (continuous_eulerWeylIntegrand n d x.rows _ _ z.convergence).comp continuous_insert

theorem permuted_anchor (v : Phases r) :
    z.permuted σ v = ((σ.sign:ℤ):ℂ) * (Complex.ofReal (exp (-z.pressure)) *
      z.physicalTorus (changeAnchor d σ.symm (angles v))) := by
  have he : relabel σ.symm (angles v) = (angles (spatialPhase v ∘ σ.symm), (v 0:Angle)) := by
    apply Prod.ext
    · funext i
      change (insertPhase (angles v)).1 (σ.symm i) = (spatialPhase v (σ.symm i):Angle)
      cases (σ.symm i) using Fin.cases <;> simp [angles,insertPhase,spatialPhase]
    · rfl
  rw [z.permuted_eq,physicalTorus,changeAnchor_apply]
  have hh (α : Angle) : (d:ℕ) • α = (-(d:ℤ)) • (-α) := by simp
  rw [he,hh]
  simp only [sub_eq_add_neg]
  rw [rotate_integrand _ _ _ _ _ _ (x.size.trans z.mult.symm)]

theorem continuous_permuted : Continuous (z.permuted σ) := by
  simp_rw [show z.permuted σ = _ from funext (z.permuted_anchor σ)]
  exact continuous_const.mul (continuous_const.mul (z.continuous_physicalTorus.comp
    ((changeAnchor_continuous d σ.symm).comp (continuous_angles _))))

theorem integral_permuted :
    (∫ v in closedCube r, z.permuted σ v) =
      ((σ.sign:ℤ):ℂ) * ∫ v in closedCube r,z.centered v := by
  rw [← setIntegral_congr_set (cube_ae r),← setIntegral_congr_set (f:=z.centered) (cube_ae r)]
  simp_rw [z.permuted_anchor σ,z.centered_eq]
  rw [integral_const_mul,integral_const_mul,integral_const_mul]
  have he := integral_cube (z.physicalTorus ∘ changeAnchor d σ.symm)
    (z.continuous_physicalTorus.comp (changeAnchor_continuous d σ.symm))
  simp only [Function.comp_apply] at he
  rw [he,anchor_integral d σ.symm _ z.continuous_physicalTorus,
    ← integral_cube _ z.continuous_physicalTorus]
  rfl

def signedMean (G : Subgroup (Perm (Fin (r+3)))) (v : Phases r) :=
  (∑ σ : G, ((σ.val.sign:ℤ):ℂ) * z.permuted σ.val v) / ((Fintype.card G:ℂ)*z.leading)

theorem mean_mass (h : z.Regular A) (G : Subgroup (Perm (Fin (r+3)))) :
    (∏ i,z.sizes i) • (∫ v in closedCube r,z.signedMean G v) = z.fullMass := by
  have hi (σ : G) : IntegrableOn (fun v => ((σ.val.sign:ℤ):ℂ) * z.permuted σ.val v)
      (closedCube r) := (continuous_const.mul (z.continuous_permuted _)).continuousOn.integrableOn_compact
        isCompact_Icc
  have he (σ : G) :
      (∫ v in closedCube r, ((σ.val.sign:ℤ):ℂ) * z.permuted σ.val v) =
        (z.leading:ℂ) * ∫ v in closedCube r,z.relative v := by
    rw [integral_const_mul,z.integral_permuted]
    simp_rw [z.centered_relative h]
    rw [integral_const_mul]
    rcases Int.units_eq_one_or σ.val.sign with ha|ha <;> simp [ha,relative]
  unfold signedMean fullMass
  rw [integral_div,integral_finsetSum _ (fun σ _ => hi σ)]
  simp_rw [he]
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hl := Complex.ofReal_ne_zero.mpr (z.leading_pos h).ne'
  have hc : (Fintype.card G:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

end
end Foulkes.FixedScale.LargeBox.Saddle
