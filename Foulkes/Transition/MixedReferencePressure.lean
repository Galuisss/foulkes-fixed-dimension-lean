import Foulkes.Transition.MixedLoadPerturbation
import Foulkes.Transition.CountPressure
import Foulkes.FixedScale.Spatial.Objective

namespace Foulkes.FixedScale.Transition

open Finset Real ContinuousLinearMap
open scoped BigOperators Classical
noncomputable section

def axisDenominatorPressure (d : ℕ) (v : ℝ) : ℝ :=
  ∑ i ∈ range d, binaryPotential (v*((i:ℝ)+1))

private theorem pressure_parts_one_eq_discrete {r : ℕ} (d : ℕ) (w : Fin (r+2) → ℝ) :
    Spatial.pressure (Spatial.parts (r+2) d 1) 0 w =
      discretePressure (exp ∘ Fin.cons 0 w) d 1 := by
  unfold Spatial.pressure Spatial.parts discretePressure
  rw [LargeBox.sum_weight_eq (f:=fun z => -log (1-1*z)),sum_filter]
  apply sum_congr rfl
  intro α _
  have he := Spatial.logAt_exp α 0 w 0
  simp only [Nat.zero_add,pow_one,exp_zero,one_mul] at he
  simp only [binaryPotential,he,innerRealWeight,Fin.prod_univ_succ (n:=r+2),Function.comp_apply,
    Fin.cons_zero,Fin.cons_succ,exp_zero,one_mul,one_pow,Spatial.part]
  split_ifs with h
  · rfl
  · have hz : ∑ i, Spatial.part α i = 0 := by
      have hh : ¬ 1 ≤ ∑ i, Spatial.part α i := h
      omega
    have hz' (i : Fin (r+2)) : α.val i.succ = 0 := by
      have hh := single_le_sum (f:=Spatial.part α) (fun _ _ => Nat.zero_le _) (mem_univ i)
      change α.val i.succ ≤ _ at hh
      omega
    simp only [hz',pow_zero,prod_const_one,sub_self,log_zero,neg_zero]

private theorem axisDenominator_eq_mesh {r : ℕ} (d : ℕ) (w : Fin (r+2) → ℝ) :
    Color.mesh d 0 0 (Color.tilt (Fin.cons 0 w)) = axisDenominatorPressure d (w 0) := by
  rw [Color.mesh,Nat.sub_zero]
  have H (i : ℕ) : binaryPotential (0-Color.tilt (Fin.cons 0 w)*(i:ℝ)) =
      binaryPotential (w 0*i) := by simp [Color.tilt]
  simp_rw [H]
  rw [sum_range_succ']
  simp only [Nat.cast_zero,mul_zero,show binaryPotential 0 = 0 by simp [binaryPotential],
    add_zero,axisDenominatorPressure,Nat.cast_succ]

/-- The unperturbed spatial pressure with nonempty parts is exactly the
positive-color pressure at radius one plus the zero-color denominator. -/
theorem spatialPressure_parts_one_eq_color_axis {r : ℕ} (d : ℕ) (w : Fin (r+2) → ℝ) :
    Spatial.pressure (Spatial.parts (r+2) d 1) 0 w =
      positiveCountPressure d (fun k => exp (w k)) 0 + axisDenominatorPressure d (w 0) := by
  rw [pressure_parts_one_eq_discrete,← exp_zero,
    pressure_eq_counts d (Fin.cons 0 w) (by simp) 0,axisDenominator_eq_mesh]
  rfl

private theorem axisDenominatorPressure_hasDerivAt {v : ℝ} (hv : v < 0) (d : ℕ) :
    HasDerivAt (axisDenominatorPressure d) (axisDenominatorLoad d v) v := by
  unfold axisDenominatorPressure axisDenominatorLoad
  apply HasDerivAt.fun_sum
  intro i _
  have h := (hasDerivAt_binaryPotential (mul_neg_of_neg_of_pos hv (by positivity : 0 < (i:ℝ)+1))).comp
    v ((hasDerivAt_id v).mul_const ((i:ℝ)+1))
  simpa only [Function.comp_def,id,one_mul,mul_comm (binaryDensity _)] using h

/-- The corresponding spatial derivative is the actual load of the
finite nonempty reference model used for the real saddle. -/
theorem spatialLoad_parts_one_eq_color_axis {r : ℕ} (d : ℕ)
    (w : Fin (r+2) → ℝ) (hw : ∀ i, w i < 0) (k : Fin (r+2)) :
    Spatial.load (Spatial.parts (r+2) d 1) 0 w k =
      positiveSpatialLoad d w 0 k+(if k=0 then axisDenominatorLoad d (w 0) else 0) := by
  let e (i : Fin (r+2)) : ℝ := if i=k then 1 else 0
  let W (t : ℝ) := w+t • e
  have hW (t : ℝ) : W t = Spatial.perturb w k t := by
    funext i
    simp only [W,Pi.add_apply,Pi.smul_apply,smul_eq_mul,e,Spatial.perturb]
    split_ifs <;> simp
  have h0 : W 0 = w := by simp [W]
  have hW' : HasDerivAt W e 0 := by
    simpa only [W,id,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add w
  have hnonempty : Spatial.NonemptyParts (Spatial.parts (r+2) d 1) := fun α hα =>
    (mem_filter.mp hα).2
  have hL := Spatial.objective_deriv (v:=w) hnonempty (fun _ => 0) le_rfl hw k
  simp only [Spatial.objective,zero_mul,sum_const_zero,add_zero,sub_zero,← hW,
    spatialPressure_parts_one_eq_color_axis] at hL
  have hlog (i : PositiveAlphabet r d) : 0+positiveSpatialLog i w < 0 := by
    simp only [zero_add,positiveSpatialLog_apply]
    obtain ⟨j,hj⟩ := i.property
    exact sum_neg' (fun l _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hw l).le)
      ⟨j.succ,mem_univ _,mul_neg_of_pos_of_neg (by exact_mod_cast hj) (hw _)⟩
  have hPF : HasFDerivAt (𝕜:=ℝ) (fun v => positiveCountPressure d (fun i => exp (v i)) 0)
      (∑ i, positiveSpatialLoad d w 0 i • ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ => ℝ) i) (W 0) := by
    rw [h0]
    exact positiveCountPressure_hasFDerivAt_spatial w 0 hlog
  have hP := hPF.comp_hasDerivAt 0 hW'
  have hproj : HasDerivAt (fun t => W t 0) (e 0) 0 :=
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (r+2) => ℝ) 0).hasFDerivAt).comp_hasDerivAt 0 hW'
  have hA := (axisDenominatorPressure_hasDerivAt (hw 0) d).comp_of_eq 0 hproj
    (congrFun h0 0).symm
  have hp : HasDerivAt (fun t => positiveCountPressure d (fun k => exp (W t k)) 0 +
      axisDenominatorPressure d (W t 0))
      (positiveSpatialLoad d w 0 k+(if k=0 then axisDenominatorLoad d (w 0) else 0)) 0 := by
    have hh := hP.add hA
    convert hh using 1
    · rfl
    · simp only [_root_.sum_apply,smul_apply,smul_eq_mul,proj_apply,e,mul_ite,mul_one,mul_zero,
        sum_ite_eq',mem_univ,ite_true,eq_comm (a:=(0:Fin (r+2)))]
  exact hL.unique hp

/-- The unperturbed mixed gradient uses the two finite spatial pressure
models with nonempty parts and zero count tilt. -/
def mixedReferenceLoad {r : ℕ} (x : Configuration r) (t : ℝ)
    (w : Fin (r+2) → ℝ) (k : Fin (r+2)) : ℝ :=
  (1-t)*Spatial.load (Spatial.parts (r+2) x.a 1) 0 w k+
    t*Spatial.load (Spatial.parts (r+2) x.b 1) 0 w k

/-- The true mixed spatial gradient is a perturbation of the finite
reference gradient, controlled by the positive-color curvature and
the exponentially small numerator gradients. -/
theorem mixedReferenceLoad_sub_mixedSpatialLoad_le {r : ℕ} (x : Configuration r) (t s ξ : ℝ)
    (w : Fin (r+2) → ℝ) (hw : ∀ i, w i < 0) (hξ : ξ ≤ 0) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hsa : s < (x.a:ℝ)+1) (hsb : s < (x.b:ℝ)+1)
    (ha : exp (w 0*((x.a:ℝ)-s+1)) ≤ 1/2) (hb : exp (w 0*((x.b:ℝ)-s+1)) ≤ 1/2)
    (k : Fin (r+2)) :
    let D := mixedReferenceLoad x t w k-mixedSpatialLoad x t s ξ w k
    let v := w 0
    0 ≤ D ∧ D ≤
      (-ξ)*((1-t)*positiveSpatialCurvature x.a w 0 k+t*positiveSpatialCurvature x.b w 0 k) +
        if k=0 then ((1-t)*(4*exp ((v/2)*((x.b:ℝ)-s+1)))+
          t*(4*exp ((v/2)*((x.a:ℝ)-s+1)))) / ((-v)*(1-exp (v/2))) else 0 := by
  dsimp only
  have hlog {d : ℕ} (i : PositiveAlphabet r d) : positiveSpatialLog i w < 0 := by
    simp only [positiveSpatialLog_apply]
    obtain ⟨j,hj⟩ := i.property
    exact sum_neg' (fun l _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hw l).le)
      ⟨j.succ,mem_univ _,mul_neg_of_pos_of_neg (by exact_mod_cast hj) (hw _)⟩
  have hA := positiveSpatialLoad_sub_tilt_le (d:=x.a) w hξ hlog k
  have hB := positiveSpatialLoad_sub_tilt_le (d:=x.b) w hξ hlog k
  obtain ⟨hg₀,hg₀'⟩ := axisDenominatorLoad_sub_le (hw 0) x.a x.b s hsb hb
  obtain ⟨hg₁,hg₁'⟩ := axisDenominatorLoad_sub_le (hw 0) x.b x.a s hsa ha
  let v := w 0
  have hv : 0 < -v := neg_pos.mpr (hw 0)
  change (-v)*(axisDenominatorLoad x.a v-axisSpatialLoad x.a x.b v s) ≤ _ at hg₀'
  change (-v)*(axisDenominatorLoad x.b v-axisSpatialLoad x.b x.a v s) ≤ _ at hg₁'
  rw [← le_div_iff₀' hv,div_div] at hg₀' hg₁'
  dsimp only [v] at hg₀' hg₁'
  simp only [mul_comm (1-exp (w 0/2)) (-w 0),mul_div_assoc] at hg₀' hg₁'
  unfold mixedReferenceLoad mixedSpatialLoad
  rw [spatialLoad_parts_one_eq_color_axis x.a w hw,spatialLoad_parts_one_eq_color_axis x.b w hw]
  split_ifs with hk
  · constructor
    · linarith only [mul_nonneg (sub_nonneg.mpr ht') hA.1,mul_nonneg ht hB.1,
        mul_nonneg (sub_nonneg.mpr ht') hg₀,mul_nonneg ht hg₁]
    · simp only [add_div,mul_div_assoc]
      linarith only [mul_le_mul_of_nonneg_left hA.2 (sub_nonneg.mpr ht'),
        mul_le_mul_of_nonneg_left hB.2 ht,mul_le_mul_of_nonneg_left hg₀' (sub_nonneg.mpr ht'),
        mul_le_mul_of_nonneg_left hg₁' ht]
  · constructor
    · linarith only [mul_nonneg (sub_nonneg.mpr ht') hA.1,mul_nonneg ht hB.1]
    · linarith only [mul_le_mul_of_nonneg_left hA.2 (sub_nonneg.mpr ht'),
        mul_le_mul_of_nonneg_left hB.2 ht]

end
end Foulkes.FixedScale.Transition
