import Foulkes.Transition.EmptySign.Phase
import Foulkes.Transition.EmptySign.Compare
import Foulkes.Transition.EmptyComplex.Disk

namespace Foulkes.FixedScale.Transition.EmptySign

open Finset Real Filter Topology Spatial ActiveShell EmptyCenter
open LargeBox (Phases)
noncomputable section

variable {r : ℕ}

def referenceAngle {q : Configuration r} (ref : ActiveReal.Reference q) (V : Phases r) :
    Fin (r+2) → ℝ :=
  Spatial.Saddle.angle (ref.scale false V)

private theorem reference_y_div_mass {q : Configuration r} (ref : ActiveReal.Reference q)
    (hw : 2^(r+3) < ActiveReal.loads q 0) (i : Fin (r+2)) :
    exp (ref.v i)/√(ref.mass i) ≤ √(Saddle.lowerConstant r 0)/√(volume ref.v) := by
  rw [div_le_div_iff₀ (sqrt_pos.mpr (ref.mass_pos i)) (sqrt_pos.mpr ref.volume_pos),
    ← sqrt_mul (Saddle.lowerConstant_pos r 0).le,
    ← sqrt_sq (exp_pos (ref.v i)).le,← sqrt_mul (sq_nonneg _)]
  apply sqrt_le_sqrt
  have h := ref.amount_le hw (show -(0:ℝ) ≤ 0 by norm_num) i
  unfold amount at h
  rw [sq,mul_assoc]
  exact (mul_le_of_le_one_left (mul_nonneg (exp_pos _).le ref.volume_pos.le)
    (exp_le_one_iff.mpr (ref.neg i).le)).trans h

theorem referenceAngle_weighted {q : Configuration r} (ref : ActiveReal.Reference q)
    (hw : 2^(r+3) < ActiveReal.loads q 0) (V : Phases r) (i : Fin (r+2)) :
    exp (ref.v i)*width ref.v i*|referenceAngle ref V i| ≤
      (√(Saddle.lowerConstant r 0)/√(volume ref.v))*‖V‖ := by
  rw [mul_assoc,← abs_of_nonneg (ref.width_pos i).le,← abs_mul,referenceAngle,ref.angle_eval,
    abs_div,abs_of_pos (sqrt_pos.mpr (ref.mass_pos i)),← mul_div_assoc,
    mul_comm (exp (ref.v i)),mul_div_assoc]
  exact mul_le_mul (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm V i.succ)
    (reference_y_div_mass ref hw i) (by positivity) (norm_nonneg _)
    |>.trans_eq (mul_comm _ _)

theorem tailRatio_div_gap_le {v : Fin (r+2) → ℝ} (hv : ∀ i, v i < 0)
    (hsep : ∀ i : Fin (r+1), v i.succ ≤ 2*v 0) (hhead : 1/2 ≤ exp (v 0))
    (i : Fin (r+1)) :
    tailRatio v i/(1-tailRatio v i) ≤ 4*exp (v i.succ)*width v i.succ := by
  have h := (hsep i).trans_lt (by linarith only [hv 0] : 2*v 0 < v 0)
  have hr : tailRatio v i = exp (v i.succ-v 0) := by rw [tailRatio,exp_sub]
  have hr₀ : 0 ≤ tailRatio v i := by unfold tailRatio; positivity
  have hr₁ : tailRatio v i < 1 := by rw [hr,exp_lt_one_iff]; exact sub_neg.mpr h
  have hQ : tailRatio v i ≤ 2*exp (v i.succ) := by
    unfold tailRatio
    apply (div_le_iff₀ (exp_pos _)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hhead (show 0 ≤ 2*exp (v i.succ) by positivity)]
  have hg : (1-tailRatio v i)⁻¹ ≤ 2*width v i.succ := by
    have he := exp_le_exp.mpr (show v i.succ-v 0 ≤ v i.succ/2 by linarith only [hsep i])
    rw [hr]
    have hs : 0 < 1-exp (v i.succ/2) :=
      sub_pos.mpr (exp_lt_one_iff.mpr (by linarith only [hv i.succ]))
    refine (inv_anti₀ hs (sub_le_sub_left he 1)).trans ?_
    have hhalf : (1-exp (v i.succ))/2 ≤ 1-exp (v i.succ/2) := by
      have hsq : exp (v i.succ/2)^2 = exp (v i.succ) :=
        by rw [pow_two,← exp_add,add_halves]
      nlinarith only [hsq,sq_nonneg (1-exp (v i.succ/2))]
    exact (inv_anti₀ (div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (hv i.succ))) (by norm_num))
      hhalf).trans_eq (by rw [width,inv_div,div_eq_mul_inv])
  rw [div_eq_mul_inv]
  exact (mul_le_mul hQ hg (inv_nonneg.mpr (sub_pos.mpr hr₁).le) (by positivity)).trans_eq (by ring)

theorem reference_phaseWeight_le {q : Configuration r} (ref : ActiveReal.Reference q)
    (hw : 2^(r+3) < ActiveReal.loads q 0) (V : Phases r)
    {v : Fin (r+2) → ℝ} {s₀ R C : ℝ} (hs₀ : 0 ≤ s₀) (hR : 0 ≤ R) (hC : 0 < C)
    (hv : ∀ i, v i < 0) (hsep : ∀ i : Fin (r+1), v i.succ ≤ 2*v 0)
    (hhead : 1/2 ≤ exp (v 0)) (hheadRef : 1/2 ≤ exp (ref.v 0))
    (hY : ∀ i, exp (v i) ≤ C*exp (ref.v i)) (hW : ∀ i, width v i ≤ C*width ref.v i) :
    phaseWeight v (referenceAngle ref V) q.b s₀ R ≤
      (2*((q.b:ℝ)+s₀+R)/width ref.v 0 + 4*C^2*((r:ℝ)+1)) *
        ((√(Saddle.lowerConstant r 0)/√(volume ref.v))*‖V‖) := by
  let φ := referenceAngle ref V
  let U := (√(Saddle.lowerConstant r 0)/√(volume ref.v))*‖V‖
  have hU : 0 ≤ U := by unfold U; positivity
  have hTail (i : Fin (r+1)) :
      tailRatio v i/(1-tailRatio v i)*|φ i.succ| ≤ 4*C^2*U := by
    have h := tailRatio_div_gap_le hv hsep hhead i
    have hm := mul_le_mul (hY i.succ) (hW i.succ)
      (zero_le_one.trans (width_ge hv i.succ)) (by positivity)
    calc
      _ ≤ (4*exp (v i.succ)*width v i.succ)*|φ i.succ| :=
        mul_le_mul_of_nonneg_right h (abs_nonneg _)
      _ ≤ (4*(C*exp (ref.v i.succ)*(C*width ref.v i.succ)))*|φ i.succ| := by
        rw [mul_assoc (4:ℝ)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (abs_nonneg _)
      _ = (4*C^2)*(exp (ref.v i.succ)*width ref.v i.succ*|φ i.succ|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (referenceAngle_weighted ref hw V i.succ) (by positivity)
  have hTailSum : (∑ i : Fin (r+1), tailRatio v i/(1-tailRatio v i)*|φ i.succ|) ≤
      (4*C^2*((r:ℝ)+1))*U := by
    have h := sum_le_sum (s:=univ) (fun i _ => hTail i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at h
    exact h.trans_eq (by ring)
  have hφ₀ : |φ 0| ≤ 2*U/width ref.v 0 := by
    rw [le_div_iff₀ (ref.width_pos _)]
    have h := referenceAngle_weighted ref hw V 0
    have he := mul_le_mul_of_nonneg_right hheadRef (mul_nonneg (ref.width_pos 0).le (abs_nonneg (φ 0)))
    change exp (ref.v 0)*width ref.v 0*|φ 0| ≤ U at h
    nlinarith only [h,he]
  have hHead : |φ 0| *((q.b:ℝ)+s₀+R) ≤ (2*((q.b:ℝ)+s₀+R)/width ref.v 0)*U :=
    (mul_le_mul_of_nonneg_right hφ₀ (by positivity)).trans_eq (by ring)
  exact (add_le_add hHead hTailSum).trans_eq (by unfold U; ring)

end
end Foulkes.FixedScale.Transition.EmptySign
