import Foulkes.FixedScale.LargeBox.Cube
import Foulkes.FixedScale.LargeBox.Subsequence

namespace Foulkes.FixedScale.LargeBox
open MeasureTheory Foulkes.Finite Finset Real
noncomputable section
local instance : Fact (0 < (2 : ℝ) * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

theorem negative_phase (m : ℕ) (t : ℝ) :
    fourier (-(m:ℤ)) (t:Angle) = Complex.exp (-(Complex.I * ((t*m:ℝ):ℂ))) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem negative_character {r : ℕ} (m : Fin r → ℕ) (φ : Fin r → ℝ) :
    angularCharacter (fun i => -(m i:ℤ)) (angles φ) =
      Complex.exp (-(Complex.I * ((∑ i, φ i*m i:ℝ):ℂ))) := by
  simp only [angularCharacter,angles,negative_phase,Complex.ofReal_sum,mul_sum,
    ← sum_neg_distrib,Complex.exp_sum]

def extraction {r : ℕ} (x : Configuration r) (i : Fin (r+3)) :=
  x.rows i + weightStaircase (r+3) i

def adjustment {r : ℕ} (x : Configuration r) (v : Phases r) : ℝ :=
  ∑ i, v i * (weight x i-extraction x i)

namespace Saddle
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d)

def pressure := discretePressure (fun i => exp (z.v i)) d (exp z.u)
def weyl (φ : Phases r) :=
  vandermondeFactor (fun i => (exp (z.v i):ℂ) * Complex.exp (Complex.I*φ i))

def centered (v : Phases r) :=
  Complex.exp (z.centeredLog (v 0) (spatialPhase v)) * z.weyl (spatialPhase v) *
    Complex.exp (Complex.I*adjustment x (spatialPhase v))

theorem split_exponent : -z.exponent-z.logRadius = -z.pressure+adjustment x z.v := by
  change -(point z.u z.v).objective n d (weight x) - z.logRadius = _
  rw [objective_split]
  simp only [pressure,adjustment,logRadius,cost,extraction,sub_mul,sum_sub_distrib,mul_neg,
    sum_neg_distrib,mul_comm (z.v _)]
  ring

theorem pressure_exp :
    Complex.ofReal (exp (-z.pressure)) =
      ∏ α : Atom r d, ((1:ℂ)-exp (affineColorLog α z.u z.v)) := by
  rw [pressure,discretePressure,sum_weight_eq (f:=fun a => -log (1-exp z.u*a)),
    ← sum_neg_distrib,exp_sum,Complex.ofReal_prod]
  apply prod_congr rfl
  intro α _
  rw [neg_neg,← exp_weight,exp_log (sub_pos.mpr (exp_lt_one_iff.mpr (z.eqs.2.1 α))),
    Complex.ofReal_sub,Complex.ofReal_one]

theorem log_product (ψ : ℝ) (φ : Phases r) :
    Complex.exp (z.centeredLog ψ φ) =
      Complex.ofReal (exp (-z.pressure)) *
        angularEuler (fun α : Atom r d => (z.radius.t:ℂ)*complexInnerWeight
          (angularPoint (fun i => (z.radius.y i:ℂ)) (angles φ)) α) (ψ:Angle) *
        Complex.exp (-(Complex.I * (ψ*n + ∑ i, φ i*weight x i:ℝ))) := by
  rw [z.centered_factorization,z.pressure_exp,angularEuler,← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun α _ => by unfold angles; rw [z.angular_atom]

theorem centered_eq (v : Phases r) :
    z.centered v = Complex.ofReal (exp (-z.pressure)) * z.physicalIntegrand v := by
  have he : insertPhase (angles v) = (angles (spatialPhase v), (v 0:Angle)) := by
    apply Prod.ext
    · funext i; cases i using Fin.cases <;> simp [angles,insertPhase,spatialPhase]
    · rfl
  have hw :
      vandermondeFactor (angularPoint (fun i => (z.radius.y i:ℂ)) (angles (spatialPhase v))) =
      z.weyl (spatialPhase v) := by
    unfold weyl
    apply congrArg vandermondeFactor
    funext i
    exact angularPoint_coe _ _ _
  have harg : -(Complex.I * ((v 0*n+∑ i,spatialPhase v i*weight x i:ℝ):ℂ)) +
      Complex.I * adjustment x (spatialPhase v) =
      -(Complex.I * ((v 0*n:ℝ):ℂ)) + -(Complex.I * ((∑ i,spatialPhase v i*extraction x i:ℝ):ℂ)) := by
    simp only [adjustment,mul_sub,sum_sub_distrib,Complex.ofReal_add,Complex.ofReal_sub]
    ring
  rw [centered,z.log_product,physicalIntegrand,he,eulerWeylIntegrand]
  dsimp only
  unfold vandermondeFactor at hw
  have hm := negative_character (extraction x) (spatialPhase v)
  unfold extraction at hm harg
  rw [negative_phase,hw,hm]
  rw [mul_right_comm _ (z.weyl _),mul_assoc _ (Complex.exp _) (Complex.exp _),← Complex.exp_add,
    harg,Complex.exp_add]
  ring

theorem mass_integral :
    ((2*π)^(r+3):ℝ)*z.mass =
      exp (adjustment x z.v) * (∫ v in cube (r+3),z.centered v).re := by
  simp_rw [z.centered_eq]
  rw [integral_const_mul,z.integral_physical,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul,mass,z.split_exponent,exp_add]
  ring

end Saddle
end
end Foulkes.FixedScale.LargeBox
