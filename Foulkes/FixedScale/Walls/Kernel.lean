import Foulkes.FixedScale.Walls.Correction

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Foulkes.Finite Real Walls
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A δ : ℝ}
    {p : Fin (r+3) → ℂ}

theorem analyticKernel_bound (h : z.Regular A) (hδ : Admissible r A δ)
    (hp : p ∈ disk z.v z.inverseLength δ) (v : Phases r) (hv : z.scale v ∈ z.domain) :
    ‖z.analyticKernel (z.scale v) p‖ ≤
      exp (adjustmentConstant r A) * exp (-(damping r A/2 * ‖v‖^2)) := by
  have hs : ∀ i, |spatialPhase (z.scale v) i| ≤ π := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [spatialPhase] using pi_pos.le
    | succ i => exact hv.1 _
  have hu := z.deformed_decay h hδ hp _ _ rfl hs (hv.1 0) hv.2
  rw [mul_assoc,z.scaled_diagonal,neg_mul] at hu
  rw [analyticKernel,Complex.exp_add,norm_mul,mul_comm]
  refine mul_le_mul ?_ (hu.trans (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (norm_sq_le v) (half_pos (damping_pos h.one)).le))))
    (norm_nonneg _) (exp_pos _).le
  rw [Complex.norm_exp,exp_le_exp]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul]
  exact z.complexAdjustment_bound h hδ.toSmall hp _ hs

theorem deformed_holo (α : Atom r d) :
    DifferentiableAt ℂ (fun y => z.deformed y α) p := by unfold deformed; fun_prop

theorem analyticKernel_holo (h : z.Regular A) (hδ : Small r A δ)
    (hp : p ∈ disk z.v z.inverseLength δ) (v : Phases r) :
    DifferentiableAt ℂ (z.analyticKernel v) p := by
  have hlt (α : Atom r d) := (z.deformed_norm h hδ hp α).trans_lt (maxRadius_lt h.one)
  have hd (α : Atom r d) (θ t : ℝ) :
      DifferentiableAt ℂ (fun y => AtomLog.arg (z.deformed y α) θ t) p :=
    (z.deformed_holo α).mul_const _
  have he (α : Atom r d) (θ t : ℝ) :
      DifferentiableAt ℂ (fun y => AtomLog.value (z.deformed y α) θ t) p :=
    (((hd α θ t).const_sub _).clog (AtomLog.slit θ (hlt α) t)).neg
  have hf (α : Atom r d) (θ : ℝ) :
      DifferentiableAt ℂ (fun y => AtomLog.linear (z.deformed y α) θ 1) p := by
    have hg : DifferentiableAt ℂ (fun y => AtomLog.density (z.deformed y α) θ 0) p := by
      simp only [AtomLog.density,div_eq_mul_inv]
      exact (hd α θ 0).mul (((hd α θ 0).const_sub 1).inv (AtomLog.denom θ (hlt α) 0))
    exact ((he α θ 1).sub (he α θ 0)).sub
      ((hg.const_mul (Complex.I*θ)).mul_const (↑(1:ℝ)))
  have hw (i) : DifferentiableAt ℂ (z.complexLoad i) p := by
    unfold complexLoad
    apply DifferentiableAt.fun_sum
    intro α _
    have hu : 1-z.deformed p α ≠ 0 := by
      simpa [AtomLog.arg] using AtomLog.denom 0 (hlt α) 0
    simp only [div_eq_mul_inv]
    exact ((z.deformed_holo α).mul (((z.deformed_holo α).const_sub 1).inv hu)).const_mul _
  apply DifferentiableAt.cexp
  apply DifferentiableAt.add
  · exact DifferentiableAt.fun_sum fun α _ => hf α _
  · apply DifferentiableAt.const_mul
    exact DifferentiableAt.fun_sum fun i _ =>
      (((hw i).const_mul (z.correctionRate:ℂ)).const_sub 1).const_mul _

end
end Foulkes.FixedScale.LargeBox.Saddle
