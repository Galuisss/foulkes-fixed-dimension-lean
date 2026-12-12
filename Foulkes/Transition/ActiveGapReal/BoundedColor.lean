import Foulkes.Transition.ActiveGapReal.BoundedRadii
import Foulkes.Transition.ActiveGapReal.BoundedPoint

namespace Foulkes.FixedScale.Transition.ActiveGapReal

open Finset Real Spatial
noncomputable section

variable {r d : ℕ}

theorem log_colorFactor_distance {v w : Fin (r+2) → ℝ}
    (hv : ∀ i,v i < 0) (hw : ∀ i,w i < 0)
    (hv₀ : -1 ≤ v 0) (hw₀ : -1 ≤ w 0)
    (hvc : ∀ i : Fin (r+1), v i.succ ≤ 2*v 0)
    (hwc : ∀ i : Fin (r+1), w i.succ ≤ 2*w 0) {W : ℝ}
    (hW : 0 < W)
    (hV : ∀ i : Fin (r+1), width v i.succ ≤ W)
    (hU : ∀ i : Fin (r+1), width w i.succ ≤ W) :
    |log (colorFactor v)-log (colorFactor w)| ≤ 2*W*exp 1*
      ((∑ i : Fin (r+1), |exp (v i.succ)-exp (w i.succ)|)+(r+1:ℝ)*|v 0-w 0|) := by
  have hden {p : Fin (r+2) → ℝ} (hp : p 0 < 0) {i : Fin (r+1)}
      (hpi : p i.succ ≤ 2*p 0) (hwidth : width p i.succ ≤ W) :
      (2*W)⁻¹ ≤ 1-exp (p i.succ-p 0) := by
    have h₁ := (color_width_le i hp hpi).trans
      (mul_le_mul_of_nonneg_left hwidth (by norm_num))
    have hv : 0 < 1-exp (p i.succ-p 0) := sub_pos.mpr (exp_lt_one_iff.mpr
      (by linarith only [hp,hpi]))
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hv) h₁
  have hhead : |exp (-v 0)-exp (-w 0)| ≤ exp 1*|v 0-w 0| := by
    refine exp_distance_min.trans ?_
    have ht : max (exp (-v 0)) (exp (-w 0)) ≤ exp 1 :=
      max_le (exp_le_exp.mpr (by linarith only [hv₀])) (exp_le_exp.mpr (by linarith only [hw₀]))
    have hh : min 1 |(-v 0)-(-w 0)| ≤ |v 0-w 0| := by
      rw [neg_sub_neg,abs_sub_comm (w 0)]
      exact min_le_right _ _
    exact mul_le_mul ht hh (le_min zero_le_one (abs_nonneg _)) (exp_pos _).le
  have hratio (i : Fin (r+1)) :
      |exp (v i.succ-v 0)-exp (w i.succ-w 0)| ≤
        exp 1*(|exp (v i.succ)-exp (w i.succ)|+|v 0-w 0|) := by
    have he : exp (v i.succ-v 0)-exp (w i.succ-w 0) =
      (exp (v i.succ)-exp (w i.succ))*exp (-v 0)+exp (w i.succ)*(exp (-v 0)-exp (-w 0)) := by
        rw [sub_eq_add_neg (v i.succ),sub_eq_add_neg (w i.succ),exp_add,exp_add]
        ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (exp_pos (-v 0)),abs_of_pos (exp_pos (w i.succ)),mul_add]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hv₀]))
        (abs_nonneg _)).trans_eq (mul_comm _ _))
      ((mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (hw i.succ).le)).trans hhead)
  have hpoint (i : Fin (r+1)) :
      |binaryPotential (v i.succ-v 0)-binaryPotential (w i.succ-w 0)| ≤
        (2*W*exp 1)*(|exp (v i.succ)-exp (w i.succ)|+|v 0-w 0|) := by
    have hp := inv_pos.mpr (show 0 < 2*W by positivity)
    have hh := Box.abs_log_sub_le_of_lower hp (hden (hv 0) (hvc i) (hV i))
      (hden (hw 0) (hwc i) (hU i))
    unfold binaryPotential
    rw [neg_sub_neg,abs_sub_comm]
    refine hh.trans ?_
    rw [sub_sub_sub_cancel_left,abs_sub_comm,div_inv_eq_mul]
    exact (mul_le_mul_of_nonneg_right (hratio i) (by positivity)).trans_eq (by ring)
  rw [log_colorFactor (hv 0) hvc,log_colorFactor (hw 0) hwc,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s:=univ) (fun i _ => hpoint i)).trans_eq ?_)
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

/-- Uniform comparison rates for both quantities used in the adjacent
bounded-color shell comparison. -/
theorem bounded_reference_comparison_constants (r : ℕ) (M C W : ℝ)
    (hM : 0 ≤ M) (hC : 0 < C) (hW : 0 < W) :
    ∃ L > (0:ℝ), ∀ {q : Configuration r} {d : ℕ} {u : ℝ}
      (ref : ActiveReal.Reference q) (z : Saddle d (ActiveReal.loads q) u)
      (_hw : 2^(r+3) < ActiveReal.loads q 0) (_hm : -M ≤ u)
      (_hq : 1 ≤ q.aScale)
      (_hV : q.scale ≤ C*volume z.v) (_hVhi : volume z.v ≤ C*q.scale)
      (_hR : q.scale ≤ C*volume ref.v)
      (_hA : q.aScale ≤ C*(width z.v 0-1)) (_hAhi : width z.v 0 ≤ C*q.aScale)
      (_href : q.aScale ≤ C*(width ref.v 0-1))
      (_hvc : ∀ i : Fin (r+1), z.v i.succ ≤ 2*z.v 0)
      (_hrc : ∀ i : Fin (r+1), ref.v i.succ ≤ 2*ref.v 0)
      (_hWz : ∀ i : Fin (r+1), width z.v i.succ ≤ W)
      (_hWr : ∀ i : Fin (r+1), width ref.v i.succ ≤ W),
      let E := energy (parts (r+2) d 2) u z.v u ref.v/q.scale
      q.aScale*|z.v 0-ref.v 0| ≤ L*√E ∧
        |log (colorFactor z.v)-log (colorFactor ref.v)| ≤ L*√E := by
  let P := Saddle.sensitivity r M/(Saddle.lowerConstant r M*C)
  let K := max 1 (2*Saddle.lowerConstant r M*C^2*W)
  let B := C^2*(1+2*(2^(r+2)*Saddle.lowerConstant r M)*(Saddle.volumeConstant r M*(r+3)))
  let R₀ := 2*C*√(2*(4+2*B)/(P*exp (-1)))
  let R₁ := √(12*K^2/P)
  let R₂ := 2*W*exp 1*((r+1:ℝ)*R₁+(r+1:ℝ)*R₀)
  have hP : 0 < P := div_pos (Saddle.sensitivity_pos r M)
    (mul_pos (Saddle.lowerConstant_pos r M) hC)
  have hR₀ : 0 ≤ R₀ := by unfold R₀; positivity
  have hR₁ : 0 ≤ R₁ := sqrt_nonneg _
  have hR₂ : 0 ≤ R₂ := by unfold R₂; positivity
  refine ⟨1+R₀+R₂,by positivity,?_⟩
  intro q d u ref z hw hm hq hV hVhi hR hA hAhi href hvc hrc hWz hWr
  dsimp only
  let E := energy (parts (r+2) d 2) u z.v u ref.v/q.scale
  have hE : 0 ≤ E := div_nonneg (energy_nonneg (nonsingleton _ _) z.count z.neg z.count ref.neg)
    q.scale_pos.le
  have hB : 0 ≤ B := by
    unfold B Saddle.volumeConstant
    have := Saddle.lowerConstant_pos r M
    positivity
  have h₀ : q.aScale*|z.v 0-ref.v 0| ≤ R₀*√E := by
    have hh := head_reference_distance ref z hw hM hm hC hV hA hAhi href
    change _ ≤ (2*C)*√(2*(4+2*B)/(P*exp (-1))*E) at hh
    rw [sqrt_mul (by positivity : 0 ≤ 2*(4+2*B)/(P*exp (-1)))] at hh
    exact hh.trans_eq (by unfold R₀; ring)
  have h₁ (i : Fin (r+1)) : |exp (z.v i.succ)-exp (ref.v i.succ)| ≤ R₁*√E := by
    have hh := color_reference_distance ref z hw hM hm hC hV hVhi hR i.succ (hWz i)
    change _ ≤ √(12*K^2/P*E) at hh
    rw [sqrt_mul (by positivity : 0 ≤ 12*K^2/P)] at hh
    exact hh
  have h₀' : |z.v 0-ref.v 0| ≤ R₀*√E :=
    (le_mul_of_one_le_left (abs_nonneg _) hq).trans h₀
  have hsum := sum_le_sum (s:=univ) (fun i _ => h₁ i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hsum
  have h₂ := log_colorFactor_distance z.neg ref.neg (z.large_head hw) (ref.large_head hw)
    hvc hrc hW hWz hWr
  have hb : |log (colorFactor z.v)-log (colorFactor ref.v)| ≤ R₂*√E := by
    refine h₂.trans ((mul_le_mul_of_nonneg_left (add_le_add hsum
      (mul_le_mul_of_nonneg_left h₀' (by positivity))) (by positivity)).trans_eq ?_)
    unfold R₂
    ring
  exact ⟨h₀.trans (mul_le_mul_of_nonneg_right (by linarith only [hR₂]) (sqrt_nonneg E)),
    hb.trans (mul_le_mul_of_nonneg_right (by linarith only [hR₀]) (sqrt_nonneg E))⟩

end
end Foulkes.FixedScale.Transition.ActiveGapReal
