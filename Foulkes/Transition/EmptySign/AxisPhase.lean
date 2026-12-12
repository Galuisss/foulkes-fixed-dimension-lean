import Foulkes.Transition.EmptySign.PhaseBase

namespace Foulkes.FixedScale.Transition.EmptySign

open Finset Real
noncomputable section

def axisInsertion (a b : ℕ) (p s : ℂ) : ℂ :=
  axisLogComplex p a b 0 s-axisLogComplex p b a 0 s

def axisPhaseRadius (p : ℂ) (φ : ℝ) (a : ℕ) (s₀ R : ℝ) : ℝ :=
  exp (p.re*((a:ℝ)-s₀+1)+(‖p‖+|φ|)*R)

def gapSum (v : ℝ) (a b : ℕ) : ℝ := ∑ j ∈ range (b-a), exp v^j

theorem axisPhaseRadius_nonneg (p : ℂ) (φ : ℝ) (a : ℕ) (s₀ R : ℝ) :
    0 ≤ axisPhaseRadius p φ a s₀ R := (exp_pos _).le

private theorem axisNumerator_phase_le {a b : ℕ} (hab : a ≤ b) (p : ℂ) (φ : ℝ)
    (hp : p.re < 0) {s₀ R W : ℝ} {u : ℂ} (hs₀ : 0 ≤ s₀) (hR : 0 ≤ R) (hu : ‖u‖ ≤ R)
    (hW : axisPhaseRadius p φ a s₀ R ≤ W) (hsmall : W ≤ 1/2) :
    ‖axisNumeratorAt (p+Complex.I*(φ:ℂ)) (b-a) a s₀ u-axisNumeratorAt p (b-a) a s₀ u‖ ≤
      4*|φ| *((b:ℝ)+s₀+R)*W*gapSum p.re a b := by
  let p' := p+Complex.I*(φ:ℂ)
  have hρε : p'.re = p.re := by simp [p',Complex.mul_re]
  have hp' : ‖p'‖ ≤ ‖p‖+|φ| := by
    simpa [p',norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs] using
      norm_add_le p (Complex.I*(φ:ℂ))
  have hm (q : ℂ) (hq : q.re = p.re) (hqn : ‖q‖ ≤ ‖p‖+|φ|) (i : ℕ) :
      ‖Complex.exp (q*((a:ℂ)+i+1-s₀-u))‖ ≤ W*exp p.re^i := by
    have hk := numeratorAtom_norm_le q a i s₀ R u hu
    rw [hq] at hk
    refine hk.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    apply le_trans _ hW
    unfold axisPhaseRadius
    exact exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_right hqn hR) _)
  have hW₀ := (axisPhaseRadius_nonneg p φ a s₀ R).trans hW
  have hpow (i : ℕ) : exp p.re^i ≤ 1 :=
    pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr hp.le)
  simp only [axisNumeratorAt,← sum_sub_distrib,gapSum, mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  let J := (a:ℂ)+i+1-s₀-u
  have hx := hm p rfl (le_add_of_nonneg_right (abs_nonneg φ)) i
  have hy := hm p' hρε hp' i
  have hR' := (mul_le_of_le_one_right hW₀ (hpow i)).trans hsmall
  have hd : ‖p'*J-p*J‖ ≤ |φ| *((b:ℝ)+s₀+R) := by
    have he : (a:ℂ)+i+1 = ((a+i+1:ℕ):ℂ) := by push_cast; rfl
    have hi' : (a+i+1:ℝ) ≤ b := by
      exact_mod_cast (show a+i+1 ≤ b by have := mem_range.mp hi; omega)
    have hJ : ‖J‖ ≤ (b:ℝ)+s₀+R := by
      unfold J
      refine (norm_sub_le _ _).trans ?_
      refine add_le_add ?_ hu
      refine (norm_sub_le _ _).trans ?_
      rw [he,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs₀]
      simpa only [Nat.cast_add,Nat.cast_one] using add_le_add_left hi' s₀
    rw [← sub_mul,show p'-p = Complex.I*(φ:ℂ) by unfold p'; ring,norm_mul,norm_mul,
      Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hJ (abs_nonneg _)
  calc
    _ ≤ 2*(2*‖p'*J-p*J‖*(W*exp p.re^i)) :=
      (log_one_sub_diff_le (hx.trans hR') (hy.trans hR')).trans
        (mul_le_mul_of_nonneg_left (LargeBox.exp_error hy hx) (by norm_num))
    _ ≤ 2*(2*(|φ| *((b:ℝ)+s₀+R))*(W*exp p.re^i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd (by norm_num))
        (mul_nonneg hW₀ (pow_nonneg (exp_pos _).le _))) (by norm_num)
    _ = _ := by ring

theorem axisInsertion_phase_le {a b : ℕ} (hab : a ≤ b) (p : ℂ) (φ : ℝ)
    (hp : p.re < 0) {s₀ R : ℝ} {s : ℂ} (hs₀ : 0 ≤ s₀) (hR : 0 ≤ R)
    (hu : ‖s-(s₀:ℂ)‖ ≤ R) (hsmall : axisPhaseRadius p φ a s₀ R ≤ 1/2) :
    ‖axisInsertion a b (p+Complex.I*(φ:ℂ)) s-axisInsertion a b p s‖ ≤
      8*|φ| *((b:ℝ)+s₀+R)*axisPhaseRadius p φ a s₀ R*gapSum p.re a b := by
  let W := axisPhaseRadius p φ a s₀ R
  have hA : axisPhaseRadius p φ a 0 0 ≤ W := by
    unfold W axisPhaseRadius
    simp only [sub_zero,mul_zero,add_zero]
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonpos_left (show (a:ℝ)-s₀+1 ≤ a+1 by linarith) hp.le
    exact h.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hR))
  have h₀ := axisNumerator_phase_le hab p φ hp (s₀:=0) (R:=0) (u:=0)
    le_rfl le_rfl (by simp) hA hsmall
  have h₀' : ‖axisNumeratorAt (p+Complex.I*(φ:ℂ)) (b-a) a 0 0-axisNumeratorAt p (b-a) a 0 0‖ ≤
      4*|φ| *((b:ℝ)+s₀+R)*W*gapSum p.re a b := by
    refine h₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hs₀,hR]) (by positivity))
      (axisPhaseRadius_nonneg p φ a s₀ R)) (sum_nonneg fun _ _ => by positivity))
  have he (q : ℂ) : axisNumeratorAt q (b-a) a 0 s =
      axisNumeratorAt q (b-a) a s₀ (s-(s₀:ℂ)) := by
    unfold axisNumeratorAt
    apply sum_congr rfl
    intro i _
    simp only [Complex.ofReal_zero,sub_zero]
    congr 3
    ring
  have h₁ := axisNumerator_phase_le hab p φ hp hs₀ hR hu (le_refl W) hsmall
  simp only [axisInsertion,axisLogComplex_swap _ hab 0,he _]
  rw [show ∀ x y z t : ℂ, x-y-(z-t) = (x-z)-(y-t) from fun _ _ _ _ => by ring]
  exact (norm_sub_le _ _).trans ((add_le_add h₀' h₁).trans_eq (by unfold W; ring))

end
end Foulkes.FixedScale.Transition.EmptySign
