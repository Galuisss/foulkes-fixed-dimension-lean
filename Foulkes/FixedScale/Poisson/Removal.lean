import Foulkes.FixedScale.Poisson.Atom

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Real Foulkes.Finite
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d)

def occMean (α : Atom r d) := binaryDensity (affineColorLog α z.u z.v)

theorem occMean_nonneg (α : Atom r d) : 0 ≤ z.occMean α := Color.density_nonneg (z.eqs.2.1 α)

theorem occMean_sum : ∑ α, z.occMean α = n := eulerSaddleEquations_count z.d_pos z.eqs z.size

theorem occMean_weight (i : Fin (r+3)) :
    ∑ α : Atom r d, z.occMean α * (α.val i:ℝ) = weight x i := by
  rw [← z.eqs.2.2 i]; exact sum_congr rfl fun α _ => mul_comm _ _

theorem remove_count (i : Fin (r+2)) (α : ↥(marked i d)) :
    ((remove i α).val i.succ:ℝ) = (α.val.val i.succ:ℝ)-1 := by
  have hi := (mem_filter.mp α.property).2
  simp [remove,ColorMove.move,Fin.succ_ne_zero,Nat.cast_sub hi]

theorem remove_phase (i : Fin (r+2)) (α : ↥(marked i d)) (ψ : ℝ) (φ : Phases r)
    (h₀ : φ 0 = 0) (hi : φ i.succ = 0) :
    affineColorLog (remove i α) ψ φ = affineColorLog α.val ψ φ := by
  rw [affineColorLog,affineColorLog,remove,ColorMove.sum_move,h₀,hi]
  ring

theorem remove_density (i : Fin (r+2)) (α : ↥(marked i d)) :
    z.occMean α.val ≤ exp (z.v i.succ) * z.occMean (remove i α) := by
  rw [occMean,z.remove_log]
  exact ColorMove.density_shift (z.eqs.2.1 _) (z.v_nonpos _)

theorem remove_sum (i : Fin (r+2)) (F : Atom r d → ℝ) (hF : ∀ α, 0 ≤ F α) :
    ∑ α : ↥(marked i d), z.occMean α.val * F (remove i α) ≤
      exp (z.v i.succ) * ∑ α : Atom r d, z.occMean α * F α := by
  let f (α : Atom r d) := z.occMean α * F α
  have ht : (∑ α : ↥(marked i d), f (remove i α)) ≤ ∑ α, f α := by
    rw [← sum_image (remove_injective i).injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun α _ _ =>
      mul_nonneg (z.occMean_nonneg _) (hF α))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro α _
  rw [show f (remove i α) = _ from rfl]
  exact (mul_le_mul_of_nonneg_right (z.remove_density i α) (hF _)).trans_eq (mul_assoc _ _ _)

theorem affine_abs (α : Atom r d) (ψ : ℝ) (φ : Phases r) :
    |affineColorLog α ψ φ| ≤ affineColorLog α |ψ| (fun j => |φ j|) := by
  rw [affineColorLog,affineColorLog]
  exact (abs_add_le _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans_eq
    (sum_congr rfl fun j _ => by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)])))

def meanPhase (_ : Saddle x n d) (ψ : ℝ) (φ : Phases r) := |ψ| *n + ∑ j, |φ j| * weight x j

theorem phase_sum (ψ : ℝ) (φ : Phases r) :
    ∑ α : Atom r d, z.occMean α * |affineColorLog α ψ φ| ≤ z.meanPhase ψ φ := by
  refine le_trans ?_ (z.centering |ψ| (fun i => |φ i|)).le
  apply sum_le_sum
  intro α _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (affine_abs _ _ _) (z.occMean_nonneg _)

def poissonBudget (i : Fin (r+2)) (ψ : ℝ) (φ : Phases r) :=
  exp (z.v i.succ)*(4*exp (z.v i.succ)*n + 4*z.meanPhase ψ φ + 6*weight x i.succ)

theorem budget (i : Fin (r+2)) (ψ : ℝ) (φ : Phases r) (h₀ : φ 0 = 0) (hi : φ i.succ = 0) :
    ∑ α : ↥(marked i d),
      (4*exp (affineColorLog α.val z.u z.v) + 4*|affineColorLog α.val ψ φ| +
        6*((α.val.val i.succ:ℝ)-1))*z.occMean α.val ≤ z.poissonBudget i ψ φ := by
  let F := fun α : Atom r d => 4*exp (z.v i.succ)+4*|affineColorLog α ψ φ|+6*(α.val i.succ:ℝ)
  refine le_trans ?_ ((z.remove_sum i F (fun _ => by unfold F; positivity)).trans ?_)
  · apply sum_le_sum
    intro α _
    unfold F
    rw [remove_count,remove_phase _ _ ψ φ h₀ hi,mul_comm (z.occMean _)]
    have hu := exp_le_exp.mpr (show affineColorLog α.val z.u z.v ≤ z.v i.succ by
      rw [z.remove_log]; exact add_le_of_nonpos_left (z.eqs.2.1 _).le)
    exact mul_le_mul_of_nonneg_right (by linarith only [hu]) (z.occMean_nonneg _)
  · unfold F poissonBudget
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    simp only [mul_add,sum_add_distrib,mul_left_comm (z.occMean _) (4:ℝ),
      mul_left_comm (z.occMean _) (6:ℝ),← mul_sum,← sum_mul,z.occMean_sum,z.occMean_weight]
    linarith only [z.phase_sum ψ φ]

end
end Foulkes.FixedScale.LargeBox.Saddle
