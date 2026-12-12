import Foulkes.FixedScale.LargeBox.Quadratic
import Foulkes.FixedScale.LargeBox.Taylor

namespace Foulkes.FixedScale.LargeBox
open Real Finset Foulkes.Finite
noncomputable section

namespace AtomLog
variable {p : ℂ} (θ : ℝ)

theorem exp_linear (hp : ‖p‖ < 1) :
    Complex.exp (linear p θ 1) =
      (1-p) * (1-p*Complex.exp (Complex.I*θ))⁻¹ * Complex.exp (-(Complex.I*θ*density p θ 0)) := by
  have he (t : ℝ) : Complex.exp (value p θ t) = (1-arg p θ t)⁻¹ := by
    rw [value,Complex.exp_neg,Complex.exp_log (denom θ hp t)]
  rw [linear,Complex.ofReal_one,mul_one,Complex.exp_sub,Complex.exp_sub,he,he,
    Complex.exp_neg]
  simp [arg,div_eq_mul_inv,mul_comm]

theorem remainder_eq :
    remainder p θ 1 = linear p θ 1 + (θ:ℂ)^2*curve p θ 0/2 := by
  rw [remainder,mul_pow,Complex.I_sq,Complex.ofReal_one]
  ring

theorem curve_real (s : ℝ) :
    curve (exp s) θ 0 = (binaryCurvature s:ℂ) := by
  simp [curve,arg,binaryCurvature]

theorem density_real (s : ℝ) :
    density (exp s) θ 0 = (binaryDensity s:ℂ) := by
  simp [density,arg,binaryDensity]

end AtomLog

namespace Saddle
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d)
    (ψ : ℝ) (φ : Fin (r+3) → ℝ)

def centeredLog :=
  ∑ α : Atom r d, AtomLog.linear (exp (affineColorLog α z.u z.v)) (affineColorLog α ψ φ) 1

theorem centering :
    ∑ α : Atom r d, affineColorLog α ψ φ * binaryDensity (affineColorLog α z.u z.v) =
      ψ*n + ∑ i, φ i * weight x i := by
  let f (α : Atom r d) := binaryDensity (affineColorLog α z.u z.v)
  have ht (α : Atom r d) : affineColorLog α ψ φ * f α =
      ψ*f α + ∑ i, φ i * ((α.val i:ℝ)*f α) := by
    rw [affineColorLog,add_mul,sum_mul]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  have hn : ∑ α, f α = (n:ℝ) := eulerSaddleEquations_count z.d_pos z.eqs z.size
  change ∑ α : Atom r d, affineColorLog α ψ φ * f α = _
  simp_rw [ht]
  rw [sum_add_distrib,← mul_sum,hn,sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← mul_sum,z.eqs.2.2 i]

theorem centered_factorization :
    Complex.exp (z.centeredLog ψ φ) =
      (∏ α : Atom r d, ((1:ℂ)-exp (affineColorLog α z.u z.v)) *
        (1-(exp (affineColorLog α z.u z.v):ℂ)*Complex.exp (Complex.I*affineColorLog α ψ φ))⁻¹) *
      Complex.exp (-(Complex.I * (ψ*n + ∑ i, φ i * weight x i:ℝ))) := by
  rw [← z.centering,Complex.ofReal_sum,mul_sum,← sum_neg_distrib,Complex.exp_sum,
    ← prod_mul_distrib,centeredLog,Complex.exp_sum]
  apply prod_congr rfl
  intro α _
  have hp : ‖(exp (affineColorLog α z.u z.v):ℂ)‖ < 1 := by
    rw [Complex.norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_lt_one_iff.mpr (z.eqs.2.1 α)
  rw [AtomLog.exp_linear _ hp,AtomLog.density_real,Complex.ofReal_mul,mul_assoc Complex.I]

theorem expansion :
    z.centeredLog ψ φ + (z.quadratic ψ φ:ℂ)/2 =
      ∑ α : Atom r d, AtomLog.remainder (exp (affineColorLog α z.u z.v)) (affineColorLog α ψ φ) 1 := by
  rw [centeredLog,quadratic,Complex.ofReal_sum,sum_div,← sum_add_distrib]
  apply sum_congr rfl
  intro α _
  rw [AtomLog.remainder_eq,AtomLog.curve_real,Complex.ofReal_mul,Complex.ofReal_pow,mul_comm]

def cubicConstant (A : ℝ) := 2/(1-exp (-A⁻¹))^3

theorem cubicConstant_pos {A : ℝ} (hA : 1 ≤ A) : 0 < cubicConstant A := by
  have hp := zero_lt_one.trans_le hA
  have := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr hp)))
  unfold cubicConstant
  positivity

theorem cubic {A : ℝ} (h : z.Regular A) :
    ‖z.centeredLog ψ φ + (z.quadratic ψ φ:ℂ)/2‖ ≤ cubicConstant A *
      ∑ α : Atom r d, exp (affineColorLog α z.u z.v)*|affineColorLog α ψ φ|^3 := by
  rw [z.expansion,mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro α _
  have hp : ‖(exp (affineColorLog α z.u z.v):ℂ)‖ = exp (affineColorLog α z.u z.v) := by
    rw [Complex.norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
  have ht := AtomLog.taylor (affineColorLog α ψ φ) (hp.trans_lt (exp_lt_one_iff.mpr (z.eqs.2.1 α)))
  rw [hp] at ht
  refine ht.trans ?_
  have hle := exp_le_exp.mpr ((z.affine_le α).trans h.pole)
  have hden := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr
    (zero_lt_one.trans_le h.one))))
  rw [← mul_assoc,cubicConstant,div_mul_eq_mul_div (2:ℝ)]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
    (pow_pos hden 3) (pow_le_pow_left₀ hden.le (sub_le_sub_left hle _) _)) (by positivity)

end Saddle
end
end Foulkes.FixedScale.LargeBox
