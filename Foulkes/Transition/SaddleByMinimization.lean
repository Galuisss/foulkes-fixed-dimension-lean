import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Foulkes.FixedScale.Transition

open Filter Set Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A differentiable pressure with outward-pointing radial derivative
on a closed ball has a critical point strictly inside the ball. -/
theorem exists_criticalPoint_of_outward {f : E → ℝ} {Df : E → E →L[ℝ] ℝ}
    (b : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ x ∈ Metric.closedBall b ρ, HasFDerivAt f (Df x) x)
    (hout : ∀ x ∈ Metric.sphere b ρ, 0 < Df x (x-b)) :
    ∃ x ∈ Metric.ball b ρ, Df x = 0 := by
  have hcont : ContinuousOn f (Metric.closedBall b ρ) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hmin⟩ := (isCompact_closedBall b ρ).exists_isMinOn
    ⟨b,Metric.mem_closedBall_self hρ.le⟩ hcont
  have hxi : x ∈ Metric.ball b ρ := by
    by_contra! hn
    have hx' : dist x b = ρ :=
      le_antisymm (Metric.mem_closedBall.mp hx) (le_of_not_gt (fun h => hn (Metric.mem_ball.mpr h)))
    have hD := hout x (Metric.mem_sphere.mpr hx')
    let q (s : ℝ) := x+s • (b-x)
    have hq₀ : q 0 = x := by simp [q]
    have hq' : HasDerivAt q (b-x) 0 := by
      simpa only [q,id,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (b-x)).const_add x
    have hdf : HasFDerivAt f (Df x) (q 0) := by rw [hq₀]; exact hf x hx
    have hd := hdf.comp_hasDerivAt 0 hq'
    have hm (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : q s ∈ Metric.closedBall b ρ := by
      rw [Metric.mem_closedBall,dist_eq_norm,show q s-b=(1-s) • (x-b) by unfold q; module,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2),← dist_eq_norm,hx']
      exact mul_le_of_le_one_left hρ.le (sub_le_self _ hs.1)
    have hnon : 0 ≤ Df x (b-x) := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))]
        with s hs h1
      change 0 < s at hs
      rw [slope_def_field,sub_zero,Function.comp_apply,Function.comp_apply,hq₀]
      exact div_nonneg (sub_nonneg.mpr (hmin (hm s ⟨hs.le,h1.le⟩))) hs.le
    have he : Df x (b-x) = -(Df x (x-b)) := by rw [← map_neg]; congr 1; abel
    linarith only [hD,hnon,he]
  have hnh : Metric.closedBall b ρ ∈ 𝓝 x :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hxi) Metric.ball_subset_closedBall
  exact ⟨x,hxi,(hmin.isLocalMin hnh).hasFDerivAt_eq_zero (hf x hx)⟩

/-- Spatial-gradient perturbations smaller than the radial curvature
of a finite reference pressure preserve a real interior saddle. -/
theorem exists_criticalPoint_of_gradient_perturbation {f : E → ℝ} {Df : E → E →L[ℝ] ℝ}
    (G : E → E →L[ℝ] ℝ) (b : E) {ρ κ ε : ℝ} (hρ : 0 < ρ)
    (hf : ∀ x ∈ Metric.closedBall b ρ, HasFDerivAt f (Df x) x)
    (hG : ∀ x ∈ Metric.sphere b ρ, κ*ρ^2 ≤ G x (x-b))
    (hErr : ∀ x ∈ Metric.sphere b ρ, ‖Df x-G x‖ ≤ ε) (hsmall : ε < κ*ρ) :
    ∃ x ∈ Metric.ball b ρ, Df x = 0 := by
  apply exists_criticalPoint_of_outward b hρ hf
  intro x hx
  have hr : ‖x-b‖ = ρ := by rw [← dist_eq_norm]; exact Metric.mem_sphere.mp hx
  have he := ((Df x-G x).le_opNorm (x-b)).trans
    (mul_le_mul_of_nonneg_right (hErr x hx) (norm_nonneg _))
  rw [hr] at he
  change ‖Df x (x-b)-G x (x-b)‖ ≤ ε*ρ at he
  rw [Real.norm_eq_abs] at he
  have hl := (neg_le_abs (Df x (x-b)-G x (x-b))).trans he
  have hs := mul_lt_mul_of_pos_right hsmall hρ
  nlinarith only [hl,hG x hx,hs]

/-- A finite least-squares residual attains a root inside whenever
its boundary value exceeds its center value and the interior
Jacobian is surjective. -/
theorem exists_zero_of_boundary_residual {ι : Type*} [Fintype ι]
    (f : E → ι → ℝ) (D : E → E →L[ℝ] (ι → ℝ)) (b : E) {ρ : ℝ} (hρ : 0 < ρ)
    (hF : ∀ x ∈ Metric.closedBall b ρ, HasFDerivAt f (D x) x)
    (hD : ∀ x ∈ Metric.ball b ρ, Function.Surjective (D x))
    (hboundary : ∀ x ∈ Metric.sphere b ρ, (∑ i, (f b i)^2) < ∑ i, (f x i)^2) :
    ∃ x ∈ Metric.ball b ρ, f x = 0 := by
  classical
  let g (x : E) := ∑ i, (f x i)^2
  let df (x : E) : E →L[ℝ] ℝ :=
    ∑ i, (2*f x i) • (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι => ℝ) i).comp (D x)
  have hg (x : E) (hx : x ∈ Metric.closedBall b ρ) : HasFDerivAt g (df x) x := by
    apply HasFDerivAt.fun_sum
    intro i _
    have h := ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι => ℝ) i).hasFDerivAt.comp x (hF x hx)).pow 2
    simpa only [Function.comp_apply,nsmul_eq_mul,Nat.cast_ofNat,show 2-1=1 by decide,pow_one,ContinuousLinearMap.proj_apply] using h
  have hcont : ContinuousOn g (Metric.closedBall b ρ) := fun x hx =>
    (hg x hx).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hmin⟩ := (isCompact_closedBall b ρ).exists_isMinOn
    ⟨b,Metric.mem_closedBall_self hρ.le⟩ hcont
  have hi : x ∈ Metric.ball b ρ := by
    by_contra! hn
    have hx' : dist x b = ρ :=
      le_antisymm (Metric.mem_closedBall.mp hx) (le_of_not_gt (fun h => hn (Metric.mem_ball.mpr h)))
    exact ((hboundary x (Metric.mem_sphere.mpr hx')).not_ge (hmin (Metric.mem_closedBall_self hρ.le)))
  have hn : Metric.closedBall b ρ ∈ 𝓝 x :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hi) Metric.ball_subset_closedBall
  have hz := (hmin.isLocalMin hn).hasFDerivAt_eq_zero (hg x hx)
  obtain ⟨y,hy⟩ := hD x hi (f x)
  have he := congrArg (fun A : E →L[ℝ] ℝ => A y) hz
  simp only [df,_root_.sum_apply,smul_apply,ContinuousLinearMap.comp_apply,
    smul_eq_mul,ContinuousLinearMap.proj_apply,zero_apply,hy,mul_assoc] at he
  rw [← Finset.mul_sum] at he
  have hsum : (∑ i, f x i*f x i) = 0 := (mul_eq_zero.mp he).resolve_left two_ne_zero
  refine ⟨x,hi,funext fun i => ?_⟩
  have hf := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (f x i))).mp hsum i (Finset.mem_univ _)
  exact (mul_eq_zero.mp hf).elim id id

end
end Foulkes.FixedScale.Transition
