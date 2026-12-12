import Foulkes.Transition.MixedCountTails
import Mathlib.Analysis.Calculus.FDeriv.Pi

namespace Foulkes.FixedScale.Transition

open Finset Real ContinuousLinearMap
open scoped BigOperators Classical
noncomputable section

/-- The logarithmic spatial weight of a positive-color atom. -/
def positiveSpatialLog {r d : ℕ} (i : PositiveAlphabet r d) : (Fin (r+2) → ℝ) →L[ℝ] ℝ :=
  ∑ k, (i.val.2.val k:ℝ) • ContinuousLinearMap.proj k

@[simp] theorem positiveSpatialLog_apply {r d : ℕ} (i : PositiveAlphabet r d) (w : Fin (r+2) → ℝ) :
    positiveSpatialLog i w = ∑ k, (i.val.2.val k:ℝ)*w k := by
  simp only [positiveSpatialLog,_root_.sum_apply,smul_apply,smul_eq_mul,proj_apply]

theorem exp_positiveSpatialLog {r d : ℕ} (i : PositiveAlphabet r d) (w : Fin (r+2) → ℝ) :
    exp (positiveSpatialLog i w) = positiveWeight (fun k => exp (w k)) i := by
  simp only [positiveSpatialLog_apply,exp_sum,exp_nat_mul,positiveWeight]

/-- Spatial loads in the finite positive-color pressure. -/
def positiveSpatialLoad {r : ℕ} (d : ℕ) (w : Fin (r+2) → ℝ) (ξ : ℝ)
    (k : Fin (r+2)) : ℝ :=
  ∑ i : PositiveAlphabet r d, (i.val.2.val k:ℝ)*binaryDensity (ξ+positiveSpatialLog i w)

/-- Exact spatial differential at a fixed count radius. -/
theorem positiveCountPressure_hasFDerivAt_spatial {r d : ℕ} (w : Fin (r+2) → ℝ) (ξ : ℝ)
    (hc : ∀ i : PositiveAlphabet r d, ξ+positiveSpatialLog i w < 0) :
    HasFDerivAt (𝕜:=ℝ) (fun w => positiveCountPressure d (fun k => exp (w k)) ξ)
      (∑ k, positiveSpatialLoad d w ξ k • ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ => ℝ) k) w := by
  have he (w' : Fin (r+2) → ℝ) :
      positiveCountPressure d (fun k => exp (w' k)) ξ =
        ∑ i : PositiveAlphabet r d, binaryPotential (ξ+positiveSpatialLog i w') := by
    simp only [positiveCountPressure,binaryPotential,exp_add,exp_positiveSpatialLog]
  simp only [he]
  have h (i : PositiveAlphabet r d) :
      HasFDerivAt (fun w' => binaryPotential (ξ+positiveSpatialLog i w'))
        (binaryDensity (ξ+positiveSpatialLog i w) • positiveSpatialLog i) w := by
    have h := (hasDerivAt_binaryPotential (hc i)).comp_hasFDerivAt w
      ((positiveSpatialLog i).hasFDerivAt.const_add ξ)
    exact h
  refine (HasFDerivAt.fun_sum fun i _ => h i).congr_fderiv ?_
  simp only [positiveSpatialLoad,positiveSpatialLog,Finset.smul_sum,Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  rw [mul_comm]

/-- The spatial derivative of the zero-color interpolation at fixed
real count. The two sums come from denominator and numerator factors. -/
def axisSpatialLoad (d n : ℕ) (v s : ℝ) : ℝ :=
  ∑ i ∈ range d, (((i:ℝ)+1)*binaryDensity (v*((i:ℝ)+1)) -
    ((n:ℝ)+i-s+1)*binaryDensity (v*((n:ℝ)+i-s+1)))

theorem axisLogReal_eq_binaryPotential (v : ℝ) (d n : ℕ) (s : ℝ) :
    axisLogReal v d n s = ∑ i ∈ range d, (binaryPotential (v*((i:ℝ)+1)) -
      binaryPotential (v*((n:ℝ)+i-s+1))) := by
  unfold axisLogReal
  apply sum_congr rfl
  intro i _
  change log (1-exp (v*(((n+i:ℕ):ℝ)-s+1))) - log (1-exp (v*((i:ℝ)-0+1))) = _
  simp only [binaryPotential,Nat.cast_add,sub_zero]
  ring

theorem axisLogReal_hasDerivAt_spatial {v : ℝ} (hv : v < 0) (d n : ℕ) {s : ℝ}
    (hs : s < (n:ℝ)+1) :
    HasDerivAt (fun v => axisLogReal v d n s) (axisSpatialLoad d n v s) v := by
  simp only [axisLogReal_eq_binaryPotential,axisSpatialLoad]
  apply HasDerivAt.fun_sum
  intro i _
  have hp : 0 < (n:ℝ)+i-s+1 := by linarith only [hs,Nat.cast_nonneg (α:=ℝ) i]
  have h₁ := (hasDerivAt_binaryPotential (mul_neg_of_neg_of_pos hv (by positivity : 0 < (i:ℝ)+1))).comp
    v ((hasDerivAt_id v).mul_const ((i:ℝ)+1))
  have h₂ := (hasDerivAt_binaryPotential (mul_neg_of_neg_of_pos hv hp)).comp
    v ((hasDerivAt_id v).mul_const ((n:ℝ)+i-s+1))
  simpa only [Function.comp_apply,id,one_mul,mul_comm v,mul_comm (binaryDensity _)] using h₁.fun_sub h₂

/-- The vector of partial spatial derivatives in the interpolated
stationary system, with the count and count radius held fixed. -/
def mixedSpatialLoad {r : ℕ} (x : Configuration r) (t s ξ : ℝ) (w : Fin (r+2) → ℝ)
    (k : Fin (r+2)) : ℝ :=
  (if k=0 then (1-t)*axisSpatialLoad x.a x.b (w 0) s+t*axisSpatialLoad x.b x.a (w 0) s else 0) +
    (1-t)*positiveSpatialLoad x.a w ξ k+t*positiveSpatialLoad x.b w ξ k

theorem hasFDerivAt_mixedSpatialLoad {r : ℕ} (x : Configuration r) (t s ξ : ℝ)
    (w : Fin (r+2) → ℝ) (hw : w 0 < 0) (hsa : s < (x.a:ℝ)+1) (hsb : s < (x.b:ℝ)+1)
    (h₀ : ∀ i : PositiveAlphabet r x.a, ξ+positiveSpatialLog i w < 0)
    (h₁ : ∀ i : PositiveAlphabet r x.b, ξ+positiveSpatialLog i w < 0) :
    HasFDerivAt (𝕜:=ℝ) (fun w => mixedAxisPressure x (w 0) t s +
      mixedColorPressure x t (fun k => exp (w k)) ξ)
      (∑ k, mixedSpatialLoad x t s ξ w k • ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ => ℝ) k) w := by
  have hA₀ := (axisLogReal_hasDerivAt_spatial hw x.a x.b hsb).comp_hasFDerivAt w
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (r+2) => ℝ) 0).hasFDerivAt)
  have hA₁ := (axisLogReal_hasDerivAt_spatial hw x.b x.a hsa).comp_hasFDerivAt w
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (r+2) => ℝ) 0).hasFDerivAt)
  have hK₀ := positiveCountPressure_hasFDerivAt_spatial w ξ h₀
  have hK₁ := positiveCountPressure_hasFDerivAt_spatial w ξ h₁
  have h := ((hA₀.const_smul (1-t)).add (hA₁.const_smul t)).add
    ((hK₀.const_smul (1-t)).add (hK₁.const_smul t))
  refine h.congr_fderiv ?_
  ext z
  simp only [mixedSpatialLoad,add_apply,smul_apply,smul_eq_mul,_root_.sum_apply,proj_apply,
    add_mul,Finset.sum_add_distrib,mul_assoc,← mul_sum]
  have hAxis : (∑ k : Fin (r+2), (if k=0 then (1-t)*axisSpatialLoad x.a x.b (w 0) s +
      t*axisSpatialLoad x.b x.a (w 0) s else 0)*z k) =
      ((1-t)*axisSpatialLoad x.a x.b (w 0) s+t*axisSpatialLoad x.b x.a (w 0) s)*z 0 := by
    simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  rw [hAxis]
  ring

end
end Foulkes.FixedScale.Transition
