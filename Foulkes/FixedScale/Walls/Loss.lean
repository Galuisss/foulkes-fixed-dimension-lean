import Foulkes.FixedScale.Walls.Invariance

namespace Foulkes.FixedScale.LargeBox.Saddle
open Filter Topology Equiv Finset Real Walls MeasureTheory
open scoped Classical
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d)
    {σ : Perm (Fin (r+3))} {A δ : ℝ}

theorem affine_perm (σ : Perm (Fin (r+3))) (α : Atom r d) (ψ : ℝ) (φ : Phases r) :
    affineColorLog (permute d σ α) ψ (φ ∘ σ) = affineColorLog α ψ φ := by
  unfold affineColorLog
  conv_rhs => rw [← Equiv.sum_comp σ]
  rfl

theorem deformed_log (α : Atom r d) :
    (affineColorLog α z.u (z.v ∘ σ):ℂ) =
      affineColorLog α z.u z.v + z.increment (z.basePoint ∘ σ) α := by
  simp only [affineColorLog,increment,basePoint,Function.comp_apply,Complex.ofReal_add,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,mul_sub,sum_sub_distrib]
  ring

theorem density_loss (hA : 1 ≤ A) (hδ : Small r A δ)
    (hp : z.basePoint ∘ σ ∈ disk z.v z.inverseLength δ) (α : Atom r d) :
    exp (affineColorLog α z.u z.v) - exp (affineColorLog α z.u (z.v ∘ σ)) ≤
      δ*deformConstant r A*z.tilted A α := by
  let a := affineColorLog α z.u z.v
  let b := affineColorLog α z.u (z.v ∘ σ)
  let H := z.increment (z.basePoint ∘ σ) α
  have he : b-a = H.re := by
    have ht := congrArg Complex.re (z.deformed_log (σ:=σ) α)
    rw [Complex.ofReal_re,Complex.add_re,Complex.ofReal_re] at ht
    exact sub_eq_iff_eq_add'.mpr ht
  have hu := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le
  rw [← exp_add,add_sub_cancel] at hu
  have hn : a-b ≤ ‖H‖ := by linarith only [he,neg_le_abs (H.re),Complex.abs_re_le_norm H]
  refine le_trans ?_ (z.deform_linear hA hδ hp α)
  have hm := mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (le_add_of_nonneg_right (norm_nonneg H) : a ≤ a+‖H‖)) (norm_nonneg H)
  change exp a-exp b ≤ ‖H‖ * exp (a+‖H‖)
  linarith only [hu,hm,mul_le_mul_of_nonneg_right hn (exp_pos a).le]

theorem loss_permute (h : z.Regular A) (hδ : Small r A δ)
    (hp : z.basePoint ∘ σ ∈ disk z.v z.inverseLength δ) (ψ : ℝ) (φ : Phases r) :
    z.loss ψ φ - z.loss ψ (φ ∘ σ.symm) ≤
      2*δ*deformConstant r A*(momentBound r*n) := by
  have he : z.loss ψ (φ ∘ σ.symm) = ∑ α : Atom r d, exp (affineColorLog α z.u (z.v ∘ σ)) *
      (1-cos (affineColorLog α ψ φ)) := by
    apply Fintype.sum_equiv (permute d σ)
    intro α
    rw [lossTerm,affine_perm]
    have ht := affine_perm σ α ψ (φ ∘ σ.symm)
    rw [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] at ht
    rw [ht]
  have ha := hδ.pos
  have hc : 0 < deformConstant r A := by
    have := zero_lt_one.trans_le h.one
    unfold deformConstant; positivity
  rw [he,loss,← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (z.tilt_sum h) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro α _
  rw [lossTerm,← sub_mul]
  refine (mul_le_mul (z.density_loss h.one hδ hp α)
    (show 1-cos (affineColorLog α ψ φ) ≤ 2 by linarith [neg_one_le_cos (affineColorLog α ψ φ)])
    (sub_nonneg.mpr (cos_le_one _)) (by unfold tilted; positivity)).trans_eq ?_
  ring

end
end Foulkes.FixedScale.LargeBox.Saddle
