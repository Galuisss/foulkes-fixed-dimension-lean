import Foulkes.FixedScale.LargeBox.Scale

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Real MeasureTheory Filter Topology
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d)

theorem spatial_continuous : Continuous (spatialPhase (r:=r)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ i => exact continuous_apply _

theorem domain_measurable : MeasurableSet z.domain := by
  have hc : IsClosed z.domain := by
    have he : z.domain = (⋂ i, {v : Phases r | |v i| ≤ π}) ∩
        (⋂ i, {v : Phases r | z.width i * |spatialPhase v i.succ| ≤ 8}) := by
      ext v; simp [domain,central]
    rw [he]
    exact (isClosed_iInter (fun i => isClosed_le (continuous_apply i).abs continuous_const)).inter
      (isClosed_iInter (fun i => isClosed_le (continuous_const.mul
        ((continuous_apply i.succ).comp spatial_continuous).abs) continuous_const))
  exact hc.measurableSet

theorem affine_continuous (α : Atom r d) :
    Continuous fun v : Phases r => affineColorLog α (v 0) (spatialPhase v) := by
  exact (continuous_apply _).add (continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).comp spatial_continuous))

theorem kernel_measurable : AEStronglyMeasurable z.kernel volume := by
  have hc : Continuous fun v : Phases r =>
      Complex.exp (z.centeredLog (v 0) (spatialPhase v)) := by
    simp_rw [z.centered_factorization]
    apply Continuous.mul
    · apply continuous_finsetProd
      intro α _
      have hp : ‖(exp (affineColorLog α z.u z.v):ℂ)‖ < 1 := by
        rw [Complex.norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
        exact exp_lt_one_iff.mpr (z.eqs.2.1 α)
      apply continuous_const.mul
      apply Continuous.inv₀
      · exact continuous_const.sub (continuous_const.mul
          (continuous_const.mul (Complex.continuous_ofReal.comp (affine_continuous α))).cexp)
      intro v
      simpa only [AtomLog.arg,Complex.ofReal_one,mul_one] using
        AtomLog.denom (affineColorLog α (v 0) (spatialPhase v)) hp 1
    · exact (continuous_const.mul (Complex.continuous_ofReal.comp
        (((continuous_apply 0).mul continuous_const).add
          (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp spatial_continuous).mul
            continuous_const)))).neg.cexp
  exact hc.aestronglyMeasurable.indicator z.domain_measurable

def massScale : Phases r := Fin.cons (n:ℝ) (fun j : Fin (r+2) => n*z.odds j)

theorem massScale_pos (i : Fin (r+3)) : 0 < z.massScale i := by
  cases i using Fin.cases with
  | zero => exact z.n_pos
  | succ i => exact mul_pos z.n_pos (z.odds_pos i)

theorem width_le_span (i : Fin (r+2)) : (z.width i:ℝ) ≤ 2*z.span i := by
  have hle : (z.cap i:ℝ) ≤ weight x i.succ/(2*n) :=
    Nat.floor_le (div_nonneg (weight_pos _ _).le (by positivity))
  rw [show weight x i.succ/(2*n) = (z.span i-1)/2 by unfold span; ring] at hle
  rw [width,Nat.cast_max,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  exact max_le (by linarith only [z.span_ge i]) (by linarith only [z.span_ge i,hle])

theorem span_scale (v : Phases r) (i : Fin (r+2)) :
    z.span i * spatialPhase (z.scale v) i.succ = v i.succ / √(z.massScale i.succ) := by
  rw [spatialPhase,Fin.cons_succ,z.scale_eval,sizes,Fin.cons_succ, massScale,Fin.cons_succ]
  have := z.span_pos i
  field_simp

theorem size_scale (v : Phases r) (i : Fin (r+3)) :
    |z.scale v i| ≤ |v i| / √(z.massScale i) := by
  rw [z.scale_eval,abs_div,abs_of_pos (z.sizes_pos i)]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (sqrt_pos.mpr (z.massScale_pos _))
  cases i using Fin.cases with
  | zero => exact le_rfl
  | succ i => exact le_mul_of_one_le_left (sqrt_nonneg _) (z.span_ge i)

theorem mem_domain (v : Phases r) (hv : ∀ i, |v i| / √(z.massScale i) ≤ 1) :
    z.scale v ∈ z.domain := by
  refine ⟨fun i => (z.size_scale v i).trans ((hv i).trans (by linarith [pi_gt_three])),?_⟩
  intro i
  have h := hv i.succ
  rw [← abs_of_pos (sqrt_pos.mpr (z.massScale_pos i.succ)),← abs_div,
    ← z.span_scale,abs_mul,abs_of_pos (z.span_pos i)] at h
  linarith only [h,mul_le_mul_of_nonneg_right (z.width_le_span i)
    (abs_nonneg (spatialPhase (z.scale v) i.succ))]

theorem scaled_cube (v : Phases r) :
    n*z.diagonalCube (z.scale v 0) (spatialPhase (z.scale v)) =
      ∑ i, |v i|^3 / √(z.massScale i) := by
  have he (t u : ℝ) (ht : 0 < t) : t*|u/√t|^3 = |u|^3/√t := by
    rw [abs_div,abs_of_pos (sqrt_pos.mpr ht),div_pow,pow_succ (√t) 2,sq_sqrt ht.le]
    field_simp
  rw [diagonalCube,mul_add,mul_sum,Fin.sum_univ_succ (fun i => |v i|^3/√(z.massScale i))]
  congr 1
  · rw [z.scale_eval]
    exact he _ _ z.n_pos
  · apply sum_congr rfl
    intro i _
    rw [z.span_scale,← mul_assoc]
    exact he _ _ (z.massScale_pos i.succ)

end
end Foulkes.FixedScale.LargeBox.Saddle
