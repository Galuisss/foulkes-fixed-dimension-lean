import Foulkes.FixedScale.Walls.Loss

namespace Foulkes.FixedScale.LargeBox.Saddle
open Filter Topology Equiv Finset Real Walls MeasureTheory
open scoped Classical
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d)
    {σ : Perm (Fin (r+3))} {A δ : ℝ}

theorem loss_outside (h : z.Regular A) {v : Phases r} (hv : v ∈ closedCube r)
    (ho : v ∉ z.domain) :
    8*damping r A*n ≤ z.loss (v 0) (spatialPhase v) := by
  have hc := cube_mem.mp hv
  have hs : ∀ i, |spatialPhase v i| ≤ π := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [spatialPhase] using pi_pos.le
    | succ i => exact hc _
  have hp := z.phase_loss _ _ rfl hs (hc 0)
  have hh := z.outer_deficit (v 0) _ (fun ht => ho ⟨hc,ht⟩) hs
  have ha := zero_lt_one.trans_le h.one
  have hb := phaseBound_pos (r:=r)
  rw [damping]
  field_simp
  linarith only [h.count,z.n_pos,
    mul_le_mul_of_nonneg_left hp ha.le,
    mul_le_mul_of_nonneg_left hh (mul_nonneg ha.le z.block_pos.le)]

theorem analyticKernel_permute_norm (σ : Perm (Fin (r+3))) (v : Phases r) :
    ‖z.analyticKernel v (z.basePoint ∘ σ)‖ =
      ‖Complex.exp (z.centeredLog (v 0) (spatialPhase v ∘ σ.symm))‖ := by
  rw [analyticKernel,z.complexCenter_permute,z.complexAdjustment_permute,
    Complex.exp_add,norm_mul]
  simp [Complex.norm_exp]

theorem permuted_decay (h : z.Regular A) (hδ : Small r A δ)
    (hc : 2*δ*deformConstant r A*momentBound r ≤ 4*damping r A)
    (hp : z.basePoint ∘ σ ∈ disk z.v z.inverseLength δ)
    {v : Phases r} (hv : v ∈ closedCube r) (ho : v ∉ z.domain) :
    ‖z.analyticKernel v (z.basePoint ∘ σ)‖ ≤ exp (-damping r A*n) := by
  rw [z.analyticKernel_permute_norm]
  refine (z.centered_loss _ _).trans (exp_le_exp.mpr ?_)
  linarith only [z.loss_outside h hv ho,z.loss_permute h hδ hp (v 0) (spatialPhase v),
    mul_le_mul_of_nonneg_right hc z.n_pos.le]

theorem cluster_mem {G : Subgroup (Perm (Fin (r+3)))} (hδ : 0 < δ)
    (hg : z.Cluster G δ) (σ : G) :
    z.basePoint ∘ σ.val ∈ disk z.v z.inverseLength δ := by
  intro i
  rw [Function.comp_apply,basePoint,← Complex.ofReal_sub,Complex.norm_real,norm_eq_abs]
  exact (hg.disk σ i).1.trans (mul_le_mul_of_nonneg_right
    (half_le_self hδ.le) (z.inverseLength_pos _).le)

end
end Foulkes.FixedScale.LargeBox.Saddle
