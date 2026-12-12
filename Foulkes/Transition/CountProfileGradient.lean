import Foulkes.Transition.CountProfile
import Foulkes.Transition.StationaryCurveExponent
import Foulkes.Transition.SaddleByMinimization

namespace Foulkes.FixedScale.Transition

open Finset Real Set ContinuousLinearMap
open scoped BigOperators Classical
noncomputable section

/-- The real spatial objective after eliminating the scalar count. -/
def countProfileObjective {r : ℕ} (x : Configuration r) (t J : ℝ)
    (L : Fin (r+2) → ℝ) (w : Fin (r+2) → ℝ) : ℝ :=
  let s := countProfileCenter x.a x.b t J w
  let ξ := interpolatedCountTilt x.a x.b (w 0) t s
  mixedAxisPressure x (w 0) t s + mixedColorPressure x t (fun k => exp (w k)) ξ -
    s*ξ - ∑ k, L k*w k

/-- The derivative in the spatial equations, after the count and tilt
are uniquely eliminated. -/
def countProfileGradient {r : ℕ} (x : Configuration r) (t J : ℝ)
    (L : Fin (r+2) → ℝ) (w : Fin (r+2) → ℝ) : (Fin (r+2) → ℝ) →L[ℝ] ℝ :=
  let s := countProfileCenter x.a x.b t J w
  let ξ := interpolatedCountTilt x.a x.b (w 0) t s
  ∑ k, (mixedSpatialLoad x t s ξ w k-L k) • ContinuousLinearMap.proj k

/-- The gradient of the real profiled objective is precisely the
partial spatial gradient at its stationary count. -/
theorem hasFDerivAt_countProfileObjective {r : ℕ} (x : Configuration r) {t J : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hJ : 0 ≤ J) (hJa : J < (x.a:ℝ)+1)
    (L w : Fin (r+2) → ℝ) (hw : ∀ i, w i < 0)
    (hmean : interpolatedCountMean x.a x.b (fun k => exp (w k)) t 0 < J) :
    HasFDerivAt (countProfileObjective x t J L) (countProfileGradient x t J L w) w := by
  let S := countProfileCenter (r:=r) x.a x.b t J
  let V := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (r+2) => ℝ) 0
  let ξ (z : Fin (r+2) → ℝ) := interpolatedCountTilt x.a x.b (z 0) t (S z)
  have hAone : 1 ≤ x.a := (by decide : 1 ≤ 2).trans x.a_ge_two
  have hp := countProfileCenter_spec x.a_le_b hAone ht hJ hJa w hw hmean
  have hCount : S w = interpolatedCountMean x.a x.b (fun k => exp (w k)) t (ξ w) := sub_eq_zero.mp hp.2
  have hsa : S w < (x.a:ℝ)+1 := hp.1.2.trans hJa
  have hab : (x.a:ℝ) ≤ x.b := by exact_mod_cast x.a_le_b
  have hsb : S w < (x.b:ℝ)+1 := by linarith only [hsa,hab]
  have hS : DifferentiableAt ℝ S w :=
    (analyticAt_countProfileCenter x.a_le_b hAone ht hJ hJa w hw hmean).differentiableAt
  have hV : DifferentiableAt ℝ (fun u : Fin (r+2) → ℝ => u 0) w := V.differentiableAt
  have hξ : DifferentiableAt ℝ ξ w := by
    unfold ξ interpolatedCountTilt
    have hA := (hasFDerivAt_axisCountDeriv hV.hasFDerivAt hS.hasFDerivAt (hw 0) x.a x.b hsb).differentiableAt
    have hB := (hasFDerivAt_axisCountDeriv hV.hasFDerivAt hS.hasFDerivAt (hw 0) x.b x.a hsa).differentiableAt
    exact (hA.const_mul (1-t)).add (hB.const_mul t)
  have hξ₀ : ξ w ≤ 0 := add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (axisCountDeriv_nonpos (hw 0) x.a x.b hsb))
    (mul_nonpos_of_nonneg_of_nonpos ht.1 (axisCountDeriv_nonpos (hw 0) x.b x.a hsa))
  have hlog {d : ℕ} (i : PositiveAlphabet r d) : ξ w+positiveSpatialLog i w < 0 := by
    refine add_neg_of_nonpos_of_neg hξ₀ ?_
    simp only [positiveSpatialLog_apply]
    obtain ⟨j,hj⟩ := i.property
    exact sum_neg' (fun l _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hw l).le)
      ⟨j.succ,mem_univ _,mul_neg_of_pos_of_neg (by exact_mod_cast hj) (hw _)⟩
  have diffA (d n : ℕ) (hn : S w < (n:ℝ)+1) :
      DifferentiableAt ℝ (fun z : Fin (r+2) → ℝ => axisLogReal (z 0) d n (S z)) w := by
    simp only [axisLogReal_eq_binaryPotential]
    apply DifferentiableAt.fun_sum
    intro i _
    have hq : DifferentiableAt ℝ (fun z => (n:ℝ)+i-S z+1) w := (hS.const_sub _).add_const 1
    have hsgn : 0 < (n:ℝ)+i-S w+1 := by linarith only [hn,Nat.cast_nonneg (α:=ℝ) i]
    have hD := hasDerivAt_binaryPotential (mul_neg_of_neg_of_pos (hw 0) (by positivity : 0 < (i:ℝ)+1))
    exact (hD.differentiableAt.comp w (hV.mul_const _)).sub
      ((hasDerivAt_binaryPotential (mul_neg_of_neg_of_pos (hw 0) hsgn)).differentiableAt.comp w (hV.mul hq))
  have diffK (d : ℕ) : DifferentiableAt ℝ
      (fun z : Fin (r+2) → ℝ => positiveCountPressure d (fun k => exp (z k)) (ξ z)) w := by
    have he (z : Fin (r+2) → ℝ) : positiveCountPressure d (fun k => exp (z k)) (ξ z) =
        ∑ i : PositiveAlphabet r d, binaryPotential (ξ z+positiveSpatialLog i z) := by
      simp only [positiveCountPressure,binaryPotential,exp_add,exp_positiveSpatialLog]
    simp only [he]
    apply DifferentiableAt.fun_sum
    intro i _
    have f := (hasDerivAt_binaryPotential (hlog i)).differentiableAt.comp w
      (hξ.add (positiveSpatialLog i).differentiableAt)
    exact f
  have diffC : DifferentiableAt ℝ (fun z : Fin (r+2) → ℝ => ∑ k, L k*z k) w := by
    exact DifferentiableAt.fun_sum fun k _ =>
      ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (r+2) => ℝ) k).differentiableAt).const_mul (L k)
  have hdiff : DifferentiableAt ℝ (countProfileObjective x t J L) w := by
    unfold countProfileObjective mixedAxisPressure mixedColorPressure
    exact (((((diffA x.a x.b hsb).const_mul (1-t)).add ((diffA x.b x.a hsa).const_mul t)).add
      (((diffK x.a).const_mul (1-t)).add ((diffK x.b).const_mul t))).sub (hS.mul hξ)).sub diffC
  refine hdiff.hasFDerivAt.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro u
  let Z (e : ℝ) := w+e • u
  have hZ : HasDerivAt Z u 0 := by
    simpa only [Z,id,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const u).const_add w
  have hZ₀ : Z 0 = w := by simp [Z]
  let ds := fderiv ℝ S w u
  let dξ := fderiv ℝ ξ w u
  have hSZ : HasFDerivAt S (fderiv ℝ S w) (Z 0) := by rw [hZ₀]; exact hS.hasFDerivAt
  have hξZ : HasFDerivAt ξ (fderiv ℝ ξ w) (Z 0) := by rw [hZ₀]; exact hξ.hasFDerivAt
  have hS' : HasDerivAt (S ∘ Z) ds 0 := hSZ.comp_hasDerivAt 0 hZ
  have hξ' : HasDerivAt (ξ ∘ Z) dξ 0 := hξZ.comp_hasDerivAt 0 hZ
  have hd := (hZ₀.symm ▸ hdiff.hasFDerivAt).comp_hasDerivAt 0 hZ
  have h0 : HasDerivAt (fun e => Z e 0) (u 0) 0 := V.hasFDerivAt.comp_hasDerivAt 0 hZ
  have hA := axisLogReal_hasDerivAt_along h0 hS'
    (by simpa only [hZ₀] using hw 0) x.a x.b (by simpa only [Function.comp_apply,hZ₀] using hsb)
  have hB := axisLogReal_hasDerivAt_along h0 hS'
    (by simpa only [hZ₀] using hw 0) x.b x.a (by simpa only [Function.comp_apply,hZ₀] using hsa)
  have hP := positiveCountPressure_hasDerivAt_along hξ' hZ
    (fun i : PositiveAlphabet r x.a => by simpa only [Function.comp_apply,hZ₀] using hlog i)
  have hQ := positiveCountPressure_hasDerivAt_along hξ' hZ
    (fun i : PositiveAlphabet r x.b => by simpa only [Function.comp_apply,hZ₀] using hlog i)
  have hCost : HasDerivAt (fun e => ∑ k, L k*Z e k) (∑ k, L k*u k) 0 := by
    apply HasDerivAt.fun_sum
    intro k _
    let projK := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (r+2) => ℝ) k
    exact (projK.hasFDerivAt.comp_hasDerivAt 0 hZ).const_mul (L k)
  have h := (((((hA.const_mul (1-t)).add (hB.const_mul t)).add
    (((hP.const_mul (1-t)).add (hQ.const_mul t)))).sub (hS'.mul hξ')).sub hCost)
  have hEq := hd.unique h
  simp only [Function.comp_apply,hZ₀] at hEq
  rw [hEq]
  simp only [countProfileGradient,_root_.sum_apply,smul_apply,smul_eq_mul,proj_apply,mixedSpatialLoad,
    sub_mul,sum_sub_distrib,add_mul,sum_add_distrib,mul_assoc,← mul_sum,ite_mul,zero_mul,
    sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [mul_comm (u _) (positiveSpatialLoad _ _ _ _)]
  unfold interpolatedCountMean at hCount
  have hTilt : ξ w = (1-t)*axisCountDeriv (w 0) x.a x.b (S w)+t*axisCountDeriv (w 0) x.b x.a (S w) := rfl
  dsimp only [S,ξ] at hCount hTilt ⊢
  linarith only [congrArg (dξ*·) hCount,congrArg (ds*·) hTilt]

end
end Foulkes.FixedScale.Transition
