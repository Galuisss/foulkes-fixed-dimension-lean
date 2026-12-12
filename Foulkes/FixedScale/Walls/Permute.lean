import Foulkes.FixedScale.Walls.Vanish
import Mathlib.LinearAlgebra.Vandermonde

namespace Foulkes.FixedScale.LargeBox
open Filter Topology Equiv Finset Real Walls MeasureTheory
open scoped Classical
noncomputable section
variable {k : ℕ}

theorem vandermonde_permute (f : Fin k → ℂ) (σ : Perm (Fin k)) :
    vandermondeFactor (f ∘ σ) = ((σ.sign:ℤ):ℂ) * vandermondeFactor f := by
  have he (g : Fin k → ℂ) : vandermondeFactor g = (Matrix.vandermonde (-g)).det := by
    simp [Matrix.det_vandermonde,vandermondeFactor,sub_eq_add_neg,add_comm]
  rw [he,he]
  exact Matrix.det_permute σ (Matrix.vandermonde (-f))

namespace Saddle
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d)
    (σ : Perm (Fin (r+3)))

theorem deformed_permute (α : Atom r d) :
    z.deformed (z.basePoint ∘ σ) (permute d σ α) = (exp (affineColorLog α z.u z.v):ℂ) := by
  rw [← z.deformed_base]
  unfold deformed
  rw [← Equiv.sum_comp σ (fun i => (α.val i:ℂ)*z.basePoint i)]
  rfl

theorem complexLoad_permute (i) :
    z.complexLoad i (z.basePoint ∘ σ) = (weight x (σ i):ℂ) := by
  rw [← z.complexLoad_base,complexLoad,complexLoad,← Equiv.sum_comp (permute d σ)]
  apply sum_congr rfl
  intro α _
  rw [z.deformed_permute,z.deformed_base]
  rfl

theorem complexAdjustment_permute (φ : Phases r) :
    z.complexAdjustment φ (z.basePoint ∘ σ) = (adjustment x (φ ∘ σ.symm):ℂ) := by
  rw [← z.complexAdjustment_base,complexAdjustment,complexAdjustment]
  conv_rhs => rw [← Equiv.sum_comp σ]
  apply sum_congr rfl
  intro i _
  simp only [Function.comp_apply,Equiv.symm_apply_apply,z.complexLoad_permute,z.complexLoad_base]

theorem complexCenter_permute (ψ : ℝ) (φ : Phases r) :
    z.complexCenter ψ φ (z.basePoint ∘ σ) = z.centeredLog ψ (φ ∘ σ.symm) := by
  rw [complexCenter,centeredLog,← Equiv.sum_comp (permute d σ)]
  apply sum_congr rfl
  intro α _
  rw [z.deformed_permute]
  have he : affineColorLog (permute d σ α) ψ φ = affineColorLog α ψ (φ ∘ σ.symm) := by
    unfold affineColorLog
    conv_rhs => rw [← Equiv.sum_comp σ]
    simp [permute]
  rw [he]

theorem weylPoly_permute (φ : Phases r) :
    weylPoly φ (z.basePoint ∘ σ) = ((σ.sign:ℤ):ℂ) * z.weyl (φ ∘ σ.symm) := by
  rw [← z.weylPoly_base,weylPoly,weylPoly,← vandermonde_permute]
  congr 1
  funext i
  simp [leg]

theorem unanchored (ψ : ℝ) (φ : Phases r) :
    Complex.exp (z.centeredLog ψ φ) * z.weyl φ * Complex.exp (Complex.I*adjustment x φ) =
      Complex.ofReal (exp (-z.pressure)) * eulerWeylIntegrand n d x.rows
        (fun i => (z.radius.y i:ℂ)) (z.radius.t:ℂ) (angles φ,(ψ:Angle)) := by
  have hw :
      vandermondeFactor (angularPoint (fun i => (z.radius.y i:ℂ)) (angles φ)) =
      z.weyl φ := by
    unfold weyl
    apply congrArg vandermondeFactor
    funext i
    exact angularPoint_coe _ _ _
  have harg : -(Complex.I * ((ψ*n+∑ i,φ i*weight x i:ℝ):ℂ)) +
      Complex.I * adjustment x φ =
      -(Complex.I * ((ψ*n:ℝ):ℂ)) + -(Complex.I * ((∑ i,φ i*extraction x i:ℝ):ℂ)) := by
    simp only [adjustment,mul_sub,sum_sub_distrib,Complex.ofReal_add,Complex.ofReal_sub]
    ring
  rw [z.log_product,eulerWeylIntegrand]
  dsimp only
  unfold vandermondeFactor at hw
  have hm := negative_character (extraction x) φ
  unfold extraction at hm harg
  rw [negative_phase,hw,hm]
  rw [mul_right_comm _ (z.weyl _),mul_assoc _ (Complex.exp _) (Complex.exp _),← Complex.exp_add,
    harg,Complex.exp_add]
  ring

def permuted (v : Phases r) :=
  z.analyticKernel v (z.basePoint ∘ σ) * weylPoly (spatialPhase v) (z.basePoint ∘ σ)

theorem permuted_eq (v : Phases r) :
    z.permuted σ v = ((σ.sign:ℤ):ℂ) * (Complex.ofReal (exp (-z.pressure)) *
      eulerWeylIntegrand n d x.rows (fun i => (z.radius.y i:ℂ)) (z.radius.t:ℂ)
        (angles (spatialPhase v ∘ σ.symm),(v 0:Angle))) := by
  rw [permuted,analyticKernel,z.complexCenter_permute,z.complexAdjustment_permute,
    z.weylPoly_permute,Complex.exp_add,← z.unanchored]
  ring

end Saddle
end
end Foulkes.FixedScale.LargeBox
