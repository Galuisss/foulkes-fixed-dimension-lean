import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.AbsMax

namespace Foulkes.FixedScale.Walls
open Finset Metric
noncomputable section

/-- Divide by all collision points of an analytic slice. The bound
depends on the radius of the slice, never on the smallest gap. -/
theorem disk_division {ι : Type*} (s : Finset ι) (a : ι → ℂ) {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (ha : ∀ i ∈ s, ‖a i‖ ≤ R/2)
    (hd : Set.InjOn a s) (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (closedBall 0 R))
    (hb : ∀ z ∈ sphere (0:ℂ) R, ‖f z‖ ≤ M)
    (hz : ∀ i ∈ s, f (a i) = 0) :
    ‖f 0‖ ≤ M * ∏ i ∈ s, (‖a i‖/(R/2)) := by
  classical
  induction s using Finset.induction_on generalizing f M with
  | empty =>
    rw [prod_empty,mul_one]
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hf.diffContOnCl_ball (subset_refl _))
    · rwa [frontier_ball _ hR.ne']
    · exact subset_closure (mem_ball_self hR)
  | @insert i s hi ih =>
    rw [prod_insert hi]
    have hi' := ha i (mem_insert_self _ _)
    have hzero := hz i (mem_insert_self _ _)
    by_cases h₀ : a i = 0
    · rw [h₀] at hzero
      rw [hzero,norm_zero,h₀,norm_zero,zero_div,zero_mul,mul_zero]
    have hg : DifferentiableOn ℂ (dslope f (a i)) (closedBall 0 R) :=
      (Complex.differentiableOn_dslope (closedBall_mem_nhds_of_mem (by
        rw [mem_ball,dist_zero_right]; linarith))).mpr hf
    have hbound (z : ℂ) (h : z ∈ sphere (0:ℂ) R) :
        ‖dslope f (a i) z‖ ≤ M/(R/2) := by
      have he : ‖z‖ = R := by simpa [mem_sphere] using h
      have hu : R/2 ≤ ‖z-a i‖ := by linarith only [norm_sub_norm_le z (a i),he,hi']
      have hn : z ≠ a i := sub_ne_zero.mp (norm_pos_iff.mp ((half_pos hR).trans_le hu))
      rw [dslope_of_ne f hn,slope_def_field,hzero,sub_zero,norm_div]
      exact div_le_div₀ hM (hb z h) (half_pos hR) hu
    have hzeros (j) (hj : j ∈ s) : dslope f (a i) (a j) = 0 := by
      have he : a j ≠ a i := fun h => hi
        ((hd (mem_insert_of_mem hj) (mem_insert_self _ _) h) ▸ hj)
      rw [dslope_of_ne _ he,slope_def_field,hzero,hz j (mem_insert_of_mem hj)]
      simp
    have h := ih (div_nonneg hM (half_pos hR).le) (fun j hj => ha j (mem_insert_of_mem hj))
      (hd.mono (by exact_mod_cast subset_insert i s)) _ hg hbound hzeros
    rw [dslope_of_ne _ (Ne.symm h₀),slope_def_field,hzero,sub_zero,zero_sub,norm_div,norm_neg] at h
    refine ((div_le_iff₀ (norm_pos_iff.mpr h₀)).mp h).trans_eq ?_
    ring

end
end Foulkes.FixedScale.Walls
