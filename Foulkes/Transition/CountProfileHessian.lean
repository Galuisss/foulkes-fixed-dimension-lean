import Foulkes.Transition.CountProfile
import Foulkes.Transition.AxisSpatialCurvature
import Foulkes.Transition.PositiveColorHessian
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Foulkes.FixedScale.Transition

open Finset Filter Real Set ContinuousLinearMap
open scoped BigOperators Classical Topology
noncomputable section

/-- The actual spatial load after eliminating the mixed count equation. -/
def profiledSpatialLoad {r : ℕ} (x : Configuration r) (t J : ℝ)
    (w : Fin (r+2) → ℝ) : Fin (r+2) → ℝ :=
  let s := countProfileCenter x.a x.b t J w
  let ξ := interpolatedCountTilt x.a x.b (w 0) t s
  mixedSpatialLoad x t s ξ w

private theorem weightedMean_direction {r d : ℕ} (weight : PositiveAlphabet r d → ℝ)
    {w : Fin (r+2) → ℝ} {ξ : (Fin (r+2) → ℝ) → ℝ} {Dξ : (Fin (r+2) → ℝ) →L[ℝ] ℝ}
    (hξ : HasFDerivAt ξ Dξ w) (hp : ∀ i : PositiveAlphabet r d, ξ w+positiveSpatialLog i w < 0)
    (v : Fin (r+2) → ℝ) :
    HasDerivAt (fun e : ℝ => ∑ i : PositiveAlphabet r d,
      weight i*binaryDensity (ξ (w+e • v)+positiveSpatialLog i (w+e • v)))
      (∑ i : PositiveAlphabet r d, weight i*binaryCurvature (ξ w+positiveSpatialLog i w)*
        (Dξ v+positiveSpatialLog i v)) 0 := by
  let Z (e : ℝ) := w+e • v
  have hZ : HasDerivAt Z v 0 := by
    simpa only [Z,id,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add w
  have hZ₀ : Z 0 = w := by simp [Z]
  have h := hasFDerivAt_positiveWeightedMean weight hξ
    (hasFDerivAt_id (𝕜:=ℝ) w) hp
  have he := (hZ₀.symm ▸ h).comp_hasDerivAt 0 hZ
  simpa only [Function.comp_def,hZ₀,_root_.sum_apply,smul_apply,smul_eq_mul,add_apply,comp_apply,id_apply,id] using he

private theorem quadratic_eq_weightedLoads {r d : ℕ} (w v : Fin (r+2) → ℝ) (ξ τ : ℝ) :
    positiveCountSpatialQuadratic d w ξ v τ =
      τ*(∑ i : PositiveAlphabet r d, binaryCurvature (ξ+positiveSpatialLog i w)*
        (τ+positiveSpatialLog i v)) +
      ∑ k, (∑ i : PositiveAlphabet r d, (i.val.2.val k:ℝ)*binaryCurvature (ξ+positiveSpatialLog i w)*
        (τ+positiveSpatialLog i v))*v k := by
  unfold positiveCountSpatialQuadratic
  simp only [mul_sum,sum_mul]
  rw [sum_comm (s:=(univ : Finset (Fin (r+2))))]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [show (binaryCurvature (ξ+positiveSpatialLog i w)*(τ+positiveSpatialLog i v)^2) =
      τ*(binaryCurvature (ξ+positiveSpatialLog i w)*(τ+positiveSpatialLog i v)) +
      (positiveSpatialLog i v)*(binaryCurvature (ξ+positiveSpatialLog i w)*(τ+positiveSpatialLog i v)) by ring]
  simp only [positiveSpatialLog_apply,sum_mul]
  congr 1
  apply sum_congr rfl
  intro k _
  ring

/-- Eliminating the real count preserves positivity of the spatial Hessian.
The positive-color quadratic form is augmented by the two nonnegative
axis curvatures. -/
theorem exists_hasFDerivAt_profiledSpatialLoad_pos {r : ℕ} (x : Configuration r) {t J : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hJ : 0 ≤ J) (hJa : J < (x.a:ℝ)+1) (hJ₀ : J ≤ x.a)
    (w : Fin (r+2) → ℝ) (hw : ∀ i, w i < 0)
    (hmean : interpolatedCountMean x.a x.b (fun k => exp (w k)) t 0 < J) :
    ∃ D : (Fin (r+2) → ℝ) →L[ℝ] (Fin (r+2) → ℝ),
      HasFDerivAt (profiledSpatialLoad x t J) D w ∧
      ∀ v : Fin (r+2) → ℝ, v ≠ 0 → 0 < ∑ k, D v k*v k := by
  let S := countProfileCenter (r:=r) x.a x.b t J
  let ξ (z : Fin (r+2) → ℝ) := interpolatedCountTilt x.a x.b (z 0) t (S z)
  let H (z : Fin (r+2) → ℝ) := mixedSpatialLoad x t (S z) (ξ z) z
  let V := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (r+2) => ℝ) 0
  have hAone : 1 ≤ x.a := (by decide : 1 ≤ 2).trans x.a_ge_two
  have hsp := countProfileCenter_spec x.a_le_b hAone ht hJ hJa w hw hmean
  have hsa₀ : S w ≤ (x.a:ℝ) := hsp.1.2.le.trans hJ₀
  have hab : (x.a:ℝ) ≤ x.b := by exact_mod_cast x.a_le_b
  have hsb₀ : S w ≤ (x.b:ℝ) := hsa₀.trans hab
  have hsa : S w < (x.a:ℝ)+1 := by linarith only [hsa₀]
  have hsb : S w < (x.b:ℝ)+1 := by linarith only [hsb₀]
  have hcenter := analytic_countProfileCenter_spec x.a_le_b hAone ht hJ hJa w hw hmean
  have hS : DifferentiableAt ℝ S w := hcenter.1.differentiableAt
  have hξ : DifferentiableAt ℝ ξ w := by
    unfold ξ interpolatedCountTilt
    exact (((hasFDerivAt_axisCountDeriv V.hasFDerivAt hS.hasFDerivAt (hw 0) x.a x.b hsb).differentiableAt).const_mul (1-t)).add
      (((hasFDerivAt_axisCountDeriv V.hasFDerivAt hS.hasFDerivAt (hw 0) x.b x.a hsa).differentiableAt).const_mul t)
  have hadm {d : ℕ} (i : PositiveAlphabet r d) : ξ w+positiveSpatialLog i w < 0 :=
    add_neg_of_nonpos_of_neg (interpolatedCountTilt_nonpos (hw 0) ht hsa hsb) (positiveSpatialLog_neg w hw i)
  have hPk {d : ℕ} (k : Fin (r+2)) :
      DifferentiableAt ℝ (fun z => positiveSpatialLoad d z (ξ z) k) w :=
    (hasFDerivAt_positiveWeightedMean (fun i => i.val.2.val k) hξ.hasFDerivAt
      (hasFDerivAt_id (𝕜:=ℝ) w) (fun i : PositiveAlphabet r d => hadm i)).differentiableAt
  have hH : DifferentiableAt ℝ H w := by
    apply differentiableAt_pi.mpr
    intro k
    change DifferentiableAt ℝ (fun z => mixedSpatialLoad x t (S z) (ξ z) z k) w
    unfold mixedSpatialLoad
    apply DifferentiableAt.add _ ((hPk (d:=x.b) k).const_mul t)
    apply DifferentiableAt.add _ ((hPk (d:=x.a) k).const_mul (1-t))
    by_cases hk : k=0
    · simp only [hk,ite_true]
      exact ((differentiableAt_axisSpatialLoad V.differentiableAt hS (hw 0) x.a x.b hsb).const_mul (1-t)).add
        ((differentiableAt_axisSpatialLoad V.differentiableAt hS (hw 0) x.b x.a hsa).const_mul t)
    · simp only [hk,ite_false]
      exact differentiableAt_const _
  refine ⟨fderiv ℝ H w,hH.hasFDerivAt,fun v hv => ?_⟩
  let Z (e : ℝ) := w+e • v
  let ds := fderiv ℝ S w v
  let dξ := fderiv ℝ ξ w v
  let B := (1-t)*axisCountSpatialCross x.a x.b (w 0) (S w)+t*axisCountSpatialCross x.b x.a (w 0) (S w)
  let C := (1-t)*axisCenterCurvature x.a x.b (w 0) (S w)+t*axisCenterCurvature x.b x.a (w 0) (S w)
  let A := (1-t)*axisSpatialCurvature x.a x.b (w 0) (S w)+t*axisSpatialCurvature x.b x.a (w 0) (S w)
  let M (d : ℕ) := ∑ i : PositiveAlphabet r d, binaryCurvature (ξ w+positiveSpatialLog i w)*(dξ+positiveSpatialLog i v)
  let P (d : ℕ) (k : Fin (r+2)) := ∑ i : PositiveAlphabet r d,
    (i.val.2.val k:ℝ)*binaryCurvature (ξ w+positiveSpatialLog i w)*(dξ+positiveSpatialLog i v)
  have hZ : HasDerivAt Z v 0 := by
    simpa only [Z,id,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add w
  have hZ₀ : Z 0 = w := by simp [Z]
  have hSZ : HasFDerivAt S (fderiv ℝ S w) (Z 0) := by rw [hZ₀]; exact hS.hasFDerivAt
  have hξZ : HasFDerivAt ξ (fderiv ℝ ξ w) (Z 0) := by rw [hZ₀]; exact hξ.hasFDerivAt
  have hS' : HasDerivAt (fun e => S (Z e)) ds 0 := hSZ.comp_hasDerivAt 0 hZ
  have hξ' : HasDerivAt (fun e => ξ (Z e)) dξ 0 := hξZ.comp_hasDerivAt 0 hZ
  have hV' : HasDerivAt (fun e => Z e 0) (v 0) 0 := V.hasFDerivAt.comp_hasDerivAt 0 hZ
  have hAX (d n : ℕ) (hn : S w < (n:ℝ)+1) := axisCountDeriv_hasDerivAt_along hV' hS'
    (by simpa only [hZ₀] using hw 0) d n (by simpa only [hZ₀] using hn)
  have hL := hξ'.unique (((hAX x.a x.b hsb).const_mul (1-t)).add ((hAX x.b x.a hsa).const_mul t))
  rw [hZ₀] at hL
  have he₁ : dξ = v 0*B-ds*C := hL.trans (by unfold B C; ring)
  have hM (d : ℕ) : HasDerivAt (fun e => positiveCountMean d (fun k => exp (Z e k)) (ξ (Z e))) (M d) 0 := by
    simpa only [positiveCountMean,binaryDensity,exp_add,exp_positiveSpatialLog,one_mul] using
      weightedMean_direction (fun _ : PositiveAlphabet r d => 1) hξ.hasFDerivAt hadm v
  have hroot : (fun e => S (Z e)) =ᶠ[𝓝 0]
      (fun e => interpolatedCountMean x.a x.b (fun k => exp (Z e k)) t (ξ (Z e))) := by
    have hT : Tendsto Z (𝓝 0) (𝓝 w) := hZ₀ ▸ hZ.continuousAt
    have ht := hT.eventually hcenter.2
    filter_upwards [ht] with e he
    exact sub_eq_zero.mp he
  have he₂ : ds = (1-t)*M x.a+t*M x.b :=
    hS'.unique ((((hM x.a).const_mul (1-t)).add ((hM x.b).const_mul t)).congr_of_eventuallyEq hroot)
  have hAxis (d n : ℕ) (hn : S w < (n:ℝ)+1) := axisSpatialLoad_hasDerivAt_along hV' hS'
    (by simpa only [hZ₀] using hw 0) d n (by simpa only [hZ₀] using hn)
  have hD (k : Fin (r+2)) : fderiv ℝ H w v k =
      (if k=0 then v 0*A+ds*B else 0)+(1-t)*P x.a k+t*P x.b k := by
    let projK := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (r+2) => ℝ) k
    have hHZ : HasFDerivAt H (fderiv ℝ H w) (Z 0) := by rw [hZ₀]; exact hH.hasFDerivAt
    have h₀ := projK.hasFDerivAt.comp_hasDerivAt 0 (hHZ.comp_hasDerivAt 0 hZ)
    have hPP (d : ℕ) : HasDerivAt (fun e => positiveSpatialLoad d (Z e) (ξ (Z e)) k) (P d k) 0 :=
      weightedMean_direction (fun i : PositiveAlphabet r d => i.val.2.val k) hξ.hasFDerivAt hadm v
    have hk : HasDerivAt (fun e => if k=0 then (1-t)*axisSpatialLoad x.a x.b (Z e 0) (S (Z e)) +
        t*axisSpatialLoad x.b x.a (Z e 0) (S (Z e)) else 0)
        (if k=0 then v 0*A+ds*B else 0) 0 := by
      by_cases hk : k=0
      · simp only [hk,ite_true]
        have hh := ((hAxis x.a x.b hsb).const_mul (1-t)).add ((hAxis x.b x.a hsa).const_mul t)
        rw [hZ₀] at hh
        exact hh.congr_deriv (by unfold A B; ring)
      · simp only [hk,ite_false]
        exact hasDerivAt_const _ _
    exact h₀.unique ((hk.add ((hPP x.a).const_mul (1-t))).add ((hPP x.b).const_mul t))
  have htotal : ∑ k, fderiv ℝ H w v k*v k =
      (1-t)*positiveCountSpatialQuadratic x.a w (ξ w) v dξ+
      t*positiveCountSpatialQuadratic x.b w (ξ w) v dξ + A*(v 0)^2+C*ds^2 := by
    simp only [hD,add_mul,sum_add_distrib,mul_assoc,← mul_sum,ite_mul,zero_mul,sum_ite_eq',Finset.mem_univ,ite_true]
    rw [quadratic_eq_weightedLoads,quadratic_eq_weightedLoads]
    change (v 0*(A*v 0)+ds*(B*v 0)) + (1-t)*(∑ i, P x.a i*v i)+t*(∑ i, P x.b i*v i) =
      (1-t)*(dξ*M x.a+(∑ i, P x.a i*v i))+t*(dξ*M x.b+(∑ i, P x.b i*v i))+A*(v 0)^2+C*ds^2
    linear_combination -ds*he₁+dξ*he₂
  have hA : 0 ≤ A := add_nonneg
    (mul_nonneg (sub_nonneg.mpr ht.2) (axisSpatialCurvature_nonneg (hw 0) _ _ hsb₀))
    (mul_nonneg ht.1 (axisSpatialCurvature_nonneg (hw 0) _ _ hsa₀))
  have hC : 0 ≤ C := add_nonneg
    (mul_nonneg (sub_nonneg.mpr ht.2) (axisCenterCurvature_nonneg _ _ _ _))
    (mul_nonneg ht.1 (axisCenterCurvature_nonneg _ _ _ _))
  have hpa := positiveCountSpatialQuadratic_pos x.a_ge_two w v (ξ w) dξ hadm hv
  have hpb := positiveCountSpatialQuadratic_pos (x.a_ge_two.trans x.a_le_b) w v (ξ w) dξ hadm hv
  rw [htotal]
  rcases lt_or_ge t 1 with ht' | ht'
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') hpa)
        (mul_nonneg ht.1 hpb.le)) (mul_nonneg hA (sq_nonneg _))) (mul_nonneg hC (sq_nonneg _))
  · have ht' : t = 1 := le_antisymm ht.2 ht'
    simp only [ht',sub_self,zero_mul,one_mul,zero_add]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hpb (mul_nonneg hA (sq_nonneg _)))
      (mul_nonneg hC (sq_nonneg _))

/-- The profiled load has invertible spatial differential throughout the
region of strictly feasible counts. -/
theorem exists_hasFDerivAt_profiledSpatialLoad_surjective {r : ℕ} (x : Configuration r) {t J : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hJ : 0 ≤ J) (hJ₀ : J ≤ x.a)
    (w : Fin (r+2) → ℝ) (hw : ∀ i, w i < 0)
    (hmean : interpolatedCountMean x.a x.b (fun k => exp (w k)) t 0 < J) :
    ∃ D : (Fin (r+2) → ℝ) →L[ℝ] (Fin (r+2) → ℝ),
      HasFDerivAt (profiledSpatialLoad x t J) D w ∧ Function.Surjective D := by
  obtain ⟨D,hD,hPos⟩ := exists_hasFDerivAt_profiledSpatialLoad_pos x ht hJ (by linarith only [hJ₀]) hJ₀ w hw hmean
  have hInj : Function.Injective D := by
    intro u v huv
    have hz : D (u-v) = 0 := by rw [map_sub,huv,sub_self]
    by_contra! hn
    have hp := hPos (u-v) (sub_ne_zero.mpr hn)
    simp only [hz,Pi.zero_apply,zero_mul,sum_const_zero,lt_self_iff_false] at hp
  exact ⟨D,hD,LinearMap.injective_iff_surjective.mp hInj⟩

end
end Foulkes.FixedScale.Transition
