import Foulkes.FixedScale.LargeBox.Inversion
import Foulkes.FixedScale.LargeBox.Move
import Foulkes.FixedScale.BinaryLocalization

namespace Foulkes.FixedScale
open Finset Foulkes.Finite Real
noncomputable section
local instance : Fact (0 < (2 : ℝ) * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

theorem geometric_modulus {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (t : ℝ) :
    (1-p)*‖(1 - (p:ℂ)*Complex.exp (Complex.I*t))⁻¹‖ ≤
      exp (-(p*(1-Real.cos t))/4) := by
  let D := ‖1 - (p:ℂ)*Complex.exp (Complex.I*t)‖
  have hs : D^2 = (1-p)^2 + 2*p*(1-Real.cos t) := by
    unfold D
    rw [Complex.sq_norm,Complex.normSq_apply,mul_comm Complex.I]
    simp
    linarith only [congrArg (fun z : ℝ => p^2*z) (Real.sin_sq_add_cos_sq t)]
  have hg : 0 ≤ p*(1-Real.cos t) := mul_nonneg hp (sub_nonneg.mpr (cos_le_one _))
  have hD : 0 < D := by
    have : 0 ≤ D := norm_nonneg _
    nlinarith [sq_pos_of_pos (sub_pos.mpr hp')]
  have hU : D ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_cos t) hp]
  have h : p*(1-Real.cos t) ≤ 2*(D-(1-p)) := by
    have htri : D ≤ 1+p := by nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_cos t) hp]
    have : 1-p ≤ D := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr this) (show 0 ≤ 2-(D+1-p) by linarith)]
  rw [norm_inv,← div_eq_mul_inv]
  apply le_trans _ (Real.add_one_le_exp _)
  apply (div_le_iff₀ hD).mpr
  change 1-p ≤ _ * D
  linarith only [h,mul_le_mul_of_nonneg_left hU hg]

namespace LargeBox.Saddle
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d)
abbrev Atom (r d : ℕ) := InnerWeights (r+3) d

def lossTerm (ψ : ℝ) (φ : Fin (r+3) → ℝ) (α : Atom r d) : ℝ :=
  exp (affineColorLog α z.u z.v) * (1-cos (affineColorLog α ψ φ))

def loss (ψ : ℝ) (φ : Fin (r+3) → ℝ) := ∑ α : Atom r d, z.lossTerm ψ φ α

theorem term_nonneg (ψ : ℝ) (φ : Fin (r+3) → ℝ) (α : Atom r d) :
    0 ≤ z.lossTerm ψ φ α := mul_nonneg (exp_pos _).le (sub_nonneg.mpr (cos_le_one _))

theorem loss_nonneg (ψ : ℝ) (φ : Fin (r+3) → ℝ) : 0 ≤ z.loss ψ φ :=
  sum_nonneg fun α _ => z.term_nonneg ψ φ α

theorem angular_atom (ψ : ℝ) (φ : Fin (r+3) → ℝ) (α : Atom r d) :
    (z.radius.t : ℂ) * complexInnerWeight
      (angularPoint (fun i => (z.radius.y i : ℂ)) (fun i => (φ i : Angle))) α *
        fourier 1 (ψ : Angle) =
    (exp (affineColorLog α z.u z.v) : ℂ) * Complex.exp (Complex.I * affineColorLog α ψ φ) := by
  have hψ : (fourier 1 (ψ:Angle) : ℂ) = Complex.exp (Complex.I * ψ) := by
    simpa only [angularPoint,one_mul] using
      (angularPoint_coe (fun _ : Unit => (1:ℂ)) (fun _ => ψ) ())
  rw [complexInnerWeight,hψ,exp_weight,affineColorLog,innerRealWeight]
  simp only [angularPoint_coe,mul_pow,prod_mul_distrib,Complex.ofReal_prod,Complex.ofReal_pow,
    Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sum,mul_add,Complex.exp_add,mul_sum,
    Complex.exp_sum,Complex.ofReal_natCast]
  have he (i : Fin (r+3)) :
      Complex.exp (Complex.I * (φ i:ℂ)) ^ α.val i =
      Complex.exp (Complex.I * (α.val i * (φ i:ℂ))) := by
    rw [← Complex.exp_nat_mul]
    ring_nf
  simp_rw [he]
  unfold radius point
  ring

/-- Exact loss bound on the finite angular Euler product at its real saddle. -/
theorem angular_bound (ψ : ℝ) (φ : Fin (r+3) → ℝ) :
    (∏ α : Atom r d, (1-exp (affineColorLog α z.u z.v))) *
      ‖angularEuler (fun α : Atom r d => (z.radius.t : ℂ) * complexInnerWeight
        (angularPoint (fun i => (z.radius.y i : ℂ)) (fun i => (φ i : Angle))) α)
          (ψ : Angle)‖ ≤ exp (-z.loss ψ φ/4) := by
  rw [angularEuler,norm_prod,← prod_mul_distrib,loss,← sum_neg_distrib,sum_div,exp_sum]
  apply prod_le_prod₀
  · intro α _
    exact mul_nonneg (sub_nonneg.mpr (exp_lt_one_iff.mpr (z.eqs.2.1 α)).le) (norm_nonneg _)
  intro α _
  rw [z.angular_atom]
  exact geometric_modulus (exp_pos _).le (exp_lt_one_iff.mpr (z.eqs.2.1 _)) _

end LargeBox.Saddle
end
end Foulkes.FixedScale
