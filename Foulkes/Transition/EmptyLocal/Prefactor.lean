import Foulkes.Transition.EmptyLocal.SpatialInversion
import Foulkes.FixedScale.Spatial.LocalPositive

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Real Filter Spatial Spatial.Sample
open scoped Classical
noncomputable section

variable {r : ℕ}

private theorem scale_det_le_spatial (x : Sample r) (hvar : 1 ≤ x.z.variance) :
    (x.z.scale true).det ≤ (x.z.scale false).det := by
  have hDet (joint : Bool) : (x.z.scale joint).det =
      (x.z.countSize joint * ∏ i, x.z.lengths i)⁻¹ := by
    rw [x.z.scale_det,Fin.prod_univ_succ]
    rfl
  simp only [hDet,Spatial.Saddle.countSize,ite_true,Bool.false_eq_true,ite_false,one_mul]
  have hs : 1 ≤ √x.z.variance := by simpa using sqrt_le_sqrt hvar
  have hP : 0 < ∏ i, x.z.lengths i := prod_pos fun i _ => by
    simpa only [Spatial.Saddle.sizes,Fin.cons_succ] using x.z.sizes_pos false i.succ
  exact inv_anti₀ hP (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs hP.le)

private theorem normalization_spatial_le_joint :
    inversionNormalization (r:=r) false ≤ inversionNormalization (r:=r) true := by
  have hπ := pi_gt_three
  have h : √π ≤ 2*π := (sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hπ,sq_nonneg (π-3)]⟩)
  unfold inversionNormalization
  simp only [Bool.false_eq_true,ite_false,ite_true]
  rw [show r+3 = r+2+1 by omega,pow_succ]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- The all-row Weyl, Jacobian and radius factors lose only a fixed power of the cutoff. -/
theorem spatialPrefactor_polynomial (x : Sample r) (hL : StrictAnti x.L)
    (hw : x.w 0 ≤ (x.d:ℝ)^2) (hvar : 1 ≤ x.z.variance) :
    exp (-2*(prefactorDegree r:ℝ)*log (x.d:ℝ)) ≤ spatialPrefactor x := by
  let A := x.inversionPressure - (x.n:ℝ)*x.u - ∑ i, x.w i*x.z.v i
  let W := (∏ i, x.inversionRadius i) * x.inversionLeading true
  let P := W * (x.z.scale true).det / inversionNormalization (r:=r) true
  have hp : x.inversionPrefactor true = exp A * P := by
    have hA : x.inversionPressure-x.inversionLogRadius true = A+∑ i, x.z.v i := by
      simp only [Sample.inversionLogRadius,ite_true,A,Sample.w,add_mul,one_mul,sum_add_distrib]
      ring
    unfold Sample.inversionPrefactor P W
    rw [hA,exp_add,exp_sum]
    change _ = exp A * (((∏ i, exp (x.z.v i)) * x.inversionLeading true *
      (x.z.scale true).det) / inversionNormalization (r:=r) true)
    ring
  have h := x.inversionPrefactor_polynomial true hL hw
  change exp (A-2*(prefactorDegree r:ℝ)*log (x.d:ℝ)) ≤ x.inversionPrefactor true at h
  rw [hp,show A-2*(prefactorDegree r:ℝ)*log (x.d:ℝ) =
    A+(-2*(prefactorDegree r:ℝ)*log (x.d:ℝ)) by ring,exp_add] at h
  refine ((mul_le_mul_iff_of_pos_left (exp_pos A)).mp h).trans ?_
  have hW : 0 ≤ W := mul_nonneg (prod_nonneg fun i _ => (exp_pos _).le) (x.inversionLeading_pos true).le
  unfold P spatialPrefactor
  exact div_le_div₀ (mul_nonneg hW (x.z.scale_pos false).le)
    (mul_le_mul_of_nonneg_left (scale_det_le_spatial x hvar) hW)
    (inversionNormalization_pos false) normalization_spatial_le_joint

/-- The reference Jacobian on its own has an inverse-polynomial lower bound. -/
theorem spatialJacobian_polynomial (x : Sample r) (hL : StrictAnti x.L)
    (hw : x.w 0 ≤ (x.d:ℝ)^2) (hvar : 1 ≤ x.z.variance) :
    exp (-2*(prefactorDegree r:ℝ)*log (x.d:ℝ)) ≤
      (x.z.scale false).det / inversionNormalization (r:=r) false := by
  have hR (i : Fin (r+2)) : 0 < x.inversionRadius i ∧ x.inversionRadius i ≤ 1 :=
    ⟨exp_pos _,exp_le_one_iff.mpr (x.z.neg i).le⟩
  have hW : inversionWeyl true x.inversionRadius ≤ 1 := by
    unfold inversionWeyl
    simp only [true_or,ite_true]
    refine prod_le_one₀ (fun i _ => prod_nonneg ?_) (fun i _ => prod_le_one₀ ?_ ?_)
    · intro j hj
      exact (sub_pos.mpr (exp_lt_exp.mpr (x.z.strict (mem_Ioi.mp hj)))).le
    · intro j hj
      exact (sub_pos.mpr (exp_lt_exp.mpr (x.z.strict (mem_Ioi.mp hj)))).le
    · intro j _
      exact (sub_le_self _ (hR j).1.le).trans (hR i).2
  have hS : inversionSingletons true x.inversionRadius ≤ 1 := by
    simp only [inversionSingletons,ite_true]
    refine prod_le_one₀ (fun i _ => sub_nonneg.mpr (hR i).2) (fun i _ => sub_le_self _ (hR i).1.le)
  have hWS : x.inversionLeading true ≤ 1 := by
    unfold inversionLeading
    simpa only [one_mul] using mul_le_mul hW hS (x.inversionSingletons_pos true).le zero_le_one
  have hN : (∏ i, x.inversionRadius i)*x.inversionLeading true ≤ 1 := by
    simpa only [one_mul] using mul_le_mul
      (prod_le_one₀ (fun i _ => (hR i).1.le) (fun i _ => (hR i).2))
      hWS (x.inversionLeading_pos true).le zero_le_one
  exact (spatialPrefactor_polynomial x hL hw hvar).trans
    (div_le_div_of_nonneg_right (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hN (x.z.scale_pos false).le)
      (inversionNormalization_pos false).le)

theorem eventually_spatialPrefactor_polynomial {s : ℕ → Sample r} {M : ℝ}
    (h : Regime s M) (hw : ∀ᶠ n in atTop, (s n).w 0 ≤ ((s n).d:ℝ)^2) :
    ∀ᶠ n in atTop, exp (-2*(prefactorDegree r:ℝ)*log ((s n).d:ℝ)) ≤ spatialPrefactor (s n) := by
  filter_upwards [h.order,hw,h.variance_grows.eventually_ge_atTop 1] with n hL hw hn
  exact spatialPrefactor_polynomial (s n) hL hw hn

end
end Foulkes.FixedScale.Transition.EmptyLocal
