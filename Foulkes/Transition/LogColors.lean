import Foulkes.Transition.BinomialDerivative
import Foulkes.Transition.AxisSeries

namespace Foulkes.FixedScale.CountCurve

open Finset Foulkes.Finite Foulkes.TailStability
open scoped BigOperators Classical
noncomputable section

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem derivative_logOf_mul_self (P : PowerSeries A) (hP : P.constantCoeff = 1) :
    PowerSeries.derivative (PowerSeries.logOf P) * P = PowerSeries.derivative P := by
  have hp : (P-1).constantCoeff = 0 := by simp [hP]
  have hS := PowerSeries.HasSubst.of_constantCoeff_zero' hp
  have h := congrArg (PowerSeries.subst (P-1)) (PowerSeries.derivative_log_mul_one_add_X (A:=A))
  rw [PowerSeries.subst_mul hS,PowerSeries.subst_add hS, PowerSeries.subst_X hS,
    ← PowerSeries.coe_substAlgHom hS,map_one,show 1+(P-1)=P by abel] at h
  rw [PowerSeries.coe_substAlgHom hS] at h
  rw [PowerSeries.logOf_eq,PowerSeries.derivative_subst hS,map_sub,PowerSeries.derivative_one,sub_zero]
  rw [mul_right_comm,h,one_mul]

omit [Algebra ℚ A] in
private theorem isUnit_powerSeries_of_constant_one (P : PowerSeries A) (hP : P.constantCoeff = 1) :
    IsUnit P := PowerSeries.isUnit_iff_constantCoeff.mpr (hP ▸ isUnit_one)

/-- The formal logarithm of a product of normalized series adds. -/
theorem logOf_mul_normalized (P Q : PowerSeries A) (hP : P.constantCoeff = 1)
    (hQ : Q.constantCoeff = 1) :
    PowerSeries.logOf (P*Q) = PowerSeries.logOf P + PowerSeries.logOf Q := by
  have hPQ : (P*Q).constantCoeff = 1 := by simp [hP,hQ]
  let : HasUniqueDiv A := HasUniqueDiv.of_module_rat A
  refine PowerSeries.derivative.ext ?_ (by simp [PowerSeries.constantCoeff_logOf,hP,hQ,hPQ])
  apply ((isUnit_powerSeries_of_constant_one P hP).mul (isUnit_powerSeries_of_constant_one Q hQ)).mul_right_cancel
  rw [derivative_logOf_mul_self _ hPQ, map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  calc
    _ = PowerSeries.derivative (PowerSeries.logOf P)*P*Q +
        PowerSeries.derivative (PowerSeries.logOf Q)*Q*P := by
      rw [derivative_logOf_mul_self _ hP,derivative_logOf_mul_self _ hQ]
      ring
    _ = _ := by ring

/-- Finite normalized products may be separated before logarithmic
coefficient extraction. -/
theorem logOf_prod_normalized {ι : Type*} (S : Finset ι) (P : ι → PowerSeries A)
    (h : ∀ i ∈ S, (P i).constantCoeff = 1) :
    PowerSeries.logOf (∏ i ∈ S, P i) = ∑ i ∈ S, PowerSeries.logOf (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [PowerSeries.logOf_eq]
  | @insert i S hi ih =>
      have hS : ∀ j ∈ S, (P j).constantCoeff = 1 := fun j hj => h j (mem_insert_of_mem hj)
      rw [prod_insert hi,sum_insert hi,logOf_mul_normalized _ _ (h i (mem_insert_self _ _))
        (by rw [map_prod]; exact prod_eq_one hS),ih hS]

/-- Formal logarithm of the geometric Euler atom. -/
theorem coeff_logOf_weightGeom_succ (w : A) (n : ℕ) :
    PowerSeries.coeff (n+1) (PowerSeries.logOf (weightGeom w)) =
      ((n+1:ℚ)⁻¹) • (w^(n+1)) := by
  have h0 : (weightGeom w).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_weightGeom,pow_zero]
  have h := derivative_logOf_mul_self (weightGeom w) h0
  rw [derivative_weightGeom] at h
  have he : PowerSeries.derivative (PowerSeries.logOf (weightGeom w)) =
      PowerSeries.C w * weightGeom w := by
    apply (isUnit_powerSeries_of_constant_one _ h0).mul_right_cancel
    exact h.trans ((mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm)
  have hC := congrArg (PowerSeries.coeff n) he
  rw [PowerSeries.coeff_derivative,PowerSeries.coeff_C_mul,coeff_weightGeom,
    ← pow_succ'] at hC
  have hN : ((n:ℚ)+1) ≠ 0 := by positivity
  have hh := congrArg (fun a : A => ((n+1:ℚ)⁻¹) • a) hC
  have hn : ((n:A)+1) = algebraMap ℚ A (n+1) := by simp
  rw [hn,mul_comm _ (algebraMap ℚ A _),← Algebra.smul_def,inv_smul_smul₀ hN] at hh
  exact hh

/-- The count logarithm is the sum of the logarithms of its exact
positive-color atoms, before applying Weyl extraction. -/
theorem logOf_colors_eq_sum (r d : ℕ) :
    PowerSeries.logOf (colors r d) =
      ∑ i : {i : FirstRowAlphabet (r+2) d // positiveColor i},
        PowerSeries.logOf (weightGeom (realMap r (innerWeight _ _ i.val.2))) := by
  unfold colors
  generalize (univ : Finset {i : FirstRowAlphabet (r+2) d // positiveColor i}) = S
  induction S using Finset.induction_on with
  | empty => simp [PowerSeries.logOf_eq]
  | @insert i S hi ih =>
      have h0 (w : R r) : (weightGeom w).constantCoeff = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,coeff_weightGeom,pow_zero]
      rw [prod_insert hi,sum_insert hi,logOf_mul_normalized _ _ (h0 _) (by simp [h0]),ih]

end
end Foulkes.FixedScale.CountCurve
