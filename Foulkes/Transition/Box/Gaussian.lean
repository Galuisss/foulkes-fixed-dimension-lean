import Foulkes.Transition.Box.Cumulants
import Foulkes.Transition.Box.Spectrum
import Foulkes.FixedScale.LargeBox.Cubic

namespace Foulkes.FixedScale.Transition.Box
open Finset Foulkes.Finite Real LargeBox
open scoped Classical
noncomputable section

variable {r d : ℕ}

def centeredLog (S : Finset (Atom r d)) (u : ℝ) (v : Fin (r+3) → ℝ)
    (ψ : ℝ) (φ : Fin (r+3) → ℝ) : ℂ :=
  ∑ α ∈ S, AtomLog.linear (atomRadius u v α) (affineColorLog α ψ φ) 1

def phaseMean (S : Finset (Atom r d)) (u : ℝ) (v : Fin (r+3) → ℝ)
    (ψ : ℝ) (φ : Fin (r+3) → ℝ) : ℝ :=
  ∑ α ∈ S, affineColorLog α ψ φ * binaryDensity (affineColorLog α u v)

theorem exp_centeredLog {S : Finset (Atom r d)} {u ψ : ℝ} {v φ : Fin (r+3) → ℝ}
    (hp : ∀ α ∈ S, atomRadius u v α < 1) :
    Complex.exp (centeredLog S u v ψ φ) =
      complexEuler S u v ψ φ/(realEuler S u v:ℂ) *
        Complex.exp (-(Complex.I*phaseMean S u v ψ φ)) := by
  have hreal : (realEuler S u v:ℂ) = (∏ α ∈ S, (1-(atomRadius u v α:ℂ)))⁻¹ := by
    rw [realEuler,prod_inv_distrib]
    simp only [Complex.ofReal_inv,Complex.ofReal_prod,Complex.ofReal_sub,Complex.ofReal_one]
  rw [centeredLog,complexEuler,Complex.exp_sum,hreal,div_inv_eq_mul,phaseMean,Complex.ofReal_sum,
    mul_sum,← sum_neg_distrib,Complex.exp_sum,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro α hα
  have hnorm : ‖(atomRadius u v α:ℂ)‖ < 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < atomRadius u v α from exp_pos _)]
    exact hp α hα
  rw [AtomLog.exp_linear _ hnorm]
  have he := AtomLog.density_real (affineColorLog α ψ φ) (affineColorLog α u v)
  change AtomLog.density (atomRadius u v α) (affineColorLog α ψ φ) 0 =
    (binaryDensity (affineColorLog α u v):ℂ) at he
  rw [he,Complex.ofReal_mul]
  ring

theorem centeredLog_remainder {S : Finset (Atom r d)} {u ψ : ℝ} {v φ : Fin (r+3) → ℝ} :
    centeredLog S u v ψ φ+(pressureQuadratic S u v ψ φ:ℂ)/2 =
      ∑ α ∈ S, AtomLog.remainder (atomRadius u v α) (affineColorLog α ψ φ) 1 := by
  rw [centeredLog,pressureQuadratic,Complex.ofReal_sum,sum_div,← sum_add_distrib]
  apply sum_congr rfl
  intro α _
  rw [AtomLog.remainder_eq,Complex.ofReal_mul,Complex.ofReal_pow,mul_comm]
  have h := AtomLog.curve_real (affineColorLog α ψ φ) (affineColorLog α u v)
  exact congrArg (fun z : ℂ => AtomLog.linear (atomRadius u v α) (affineColorLog α ψ φ) 1 +
    (affineColorLog α ψ φ:ℂ)^2*z/2) h.symm

theorem centered_cubic_le {S : Finset (Atom r d)} {u ψ : ℝ} {v φ : Fin (r+3) → ℝ}
    (hp : ∀ α ∈ S, atomRadius u v α < 1) :
    ‖centeredLog S u v ψ φ+(pressureQuadratic S u v ψ φ:ℂ)/2‖ ≤
      2*∑ α ∈ S, binaryThird (affineColorLog α u v) * |affineColorLog α ψ φ|^3 := by
  rw [centeredLog_remainder,mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro α hα
  have hnorm : ‖(atomRadius u v α:ℂ)‖ = atomRadius u v α := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact abs_of_pos (exp_pos _)
  have h := AtomLog.taylor (affineColorLog α ψ φ) (hnorm.trans_lt (hp α hα))
  rw [hnorm] at h
  refine h.trans ?_
  have hgap := sub_pos.mpr (hp α hα)
  have hle : 2*atomRadius u v α/(1-atomRadius u v α)^3 ≤
      2*binaryThird (affineColorLog α u v) := by
    unfold binaryThird atomRadius
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hgap.le _)
    have h₁ : 1 ≤ 1+exp (affineColorLog α u v) := le_add_of_nonneg_right (exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*exp (affineColorLog α u v) by positivity)]
  exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by ring)

namespace Rectangle
variable (B : Rectangle r d) {S : Finset (Atom r d)} {u ψ : ℝ} {v φ : Fin (r+3) → ℝ}

def cubicControl (S : Finset (Atom r d)) (u : ℝ) (v : Fin (r+3) → ℝ)
    (ψ : ℝ) (φ : Fin (r+3) → ℝ) :=
  2*(r+3:ℝ)^3 * (B.cumulant S u v 0 binaryThird * |ψ|^3 +
    ∑ i, B.cumulant S u v (Pi.single i 3) binaryThird * |(B.width i:ℝ)*φ i.succ|^3)

theorem gaussian_cubic_control (hp : ∀ α ∈ S, atomRadius u v α < 1) (hφ : φ 0 = 0) :
    ‖centeredLog S u v ψ φ+(pressureQuadratic S u v ψ φ:ℂ)/2‖ ≤ B.cubicControl S u v ψ φ := by
  have hthird (α : Atom r d) (hα : α ∈ S) : 0 ≤ binaryThird (affineColorLog α u v) := by
    have hgap : 0 < 1-exp (affineColorLog α u v) := sub_pos.mpr (hp α hα)
    unfold binaryThird
    positivity
  have hphase (α : Atom r d) : |affineColorLog α ψ φ|^3 ≤ (r+3:ℝ)^3 *
      (|ψ|^3 + ∑ i, (B.scaledOccupation α i)^3*|(B.width i:ℝ)*φ i.succ|^3) := by
    let f : Fin (r+3) → ℝ := Fin.cons ψ (fun i : Fin (r+2) => (α.val i.succ:ℝ)*φ i.succ)
    have he (i : Fin (r+2)) : |(α.val i.succ:ℝ)*φ i.succ|^3 =
        (B.scaledOccupation α i)^3*|(B.width i:ℝ)*φ i.succ|^3 := by
      have hw : 0 < (B.width i:ℝ) := Nat.cast_pos.mpr (B.width_pos i)
      unfold scaledOccupation
      rw [← mul_pow,← abs_of_nonneg (div_nonneg (Nat.cast_nonneg (α:=ℝ) (α.val i.succ)) hw.le),
        ← abs_mul]
      rw [← mul_assoc,div_mul_cancel₀ _ hw.ne']
    have h := LargeBox.Saddle.absolute_sum_cube f
    simpa only [f,Fin.sum_univ_succ (n:=r+2),Fin.cons_zero,Fin.cons_succ,Fintype.card_fin,
      Nat.cast_add,Nat.cast_ofNat,affine_of_succ _ _ _ hφ,he] using h
  have hs := sum_le_sum (s:=S) (fun α hα => mul_le_mul_of_nonneg_left (hphase α) (hthird α hα))
  refine (centered_cubic_le hp).trans ((mul_le_mul_of_nonneg_left hs (by norm_num)).trans_eq ?_)
  let P (α : Atom r d) := binaryThird (affineColorLog α u v)
  let M (i : Fin (r+2)) := |(B.width i:ℝ)*φ i.succ|^3
  change 2 * (∑ α ∈ S, P α*((r+3:ℝ)^3*(|ψ|^3 + ∑ i, (B.scaledOccupation α i)^3*M i))) = _
  have hfactor (α : Atom r d) :
      P α*((r+3:ℝ)^3*(|ψ|^3 + ∑ i, (B.scaledOccupation α i)^3*M i)) =
        (r+3:ℝ)^3*(P α*|ψ|^3+∑ i, P α*(B.scaledOccupation α i)^3*M i) := by
    rw [mul_left_comm (P _),mul_add,mul_sum]
    simp only [mul_assoc]
  simp_rw [hfactor]
  rw [← mul_sum,sum_add_distrib,← sum_mul,sum_comm (s:=S)]
  simp_rw [← sum_mul]
  unfold cubicControl cumulant
  simp only [Pi.zero_apply,pow_zero,prod_const_one,mul_one,
    prod_single_exponent (hf:=fun _ => pow_zero _),P,M,mul_assoc]

theorem gaussian_relative_error (hp : ∀ α ∈ S, atomRadius u v α < 1) (hφ : φ 0 = 0)
    (hsmall : B.cubicControl S u v ψ φ ≤ 1) :
    ‖(complexEuler S u v ψ φ/(realEuler S u v:ℂ) *
      Complex.exp (-(Complex.I*phaseMean S u v ψ φ))) /
        Complex.exp (-(pressureQuadratic S u v ψ φ:ℂ)/2) - 1‖ ≤
      2*B.cubicControl S u v ψ φ := by
  rw [← exp_centeredLog hp,← Complex.exp_sub,neg_div,sub_neg_eq_add]
  have h := B.gaussian_cubic_control (ψ:=ψ) hp hφ
  exact (Complex.norm_exp_sub_one_le (h.trans hsmall)).trans (mul_le_mul_of_nonneg_left h (by norm_num))

end Rectangle
end
end Foulkes.FixedScale.Transition.Box
