import Foulkes.Transition.EmptySign.AxisPhase
import Foulkes.Transition.EmptySign.ShellPhase
import Foulkes.Transition.EmptySign.Basic

namespace Foulkes.FixedScale.Transition.EmptySign

open Finset Real Spatial ActiveShell EmptyCenter
noncomputable section

variable {r : ℕ}

theorem axisPhaseRadius_le {a : ℕ} {p : ℂ} {φ v s₀ R K : ℝ}
    (hv : v < 0) (hs₀ : 0 ≤ s₀) (hs : s₀ ≤ a)
    (hp : ‖p-(v:ℂ)‖*((a:ℝ)+1) ≤ K) (hR : (‖p‖+|φ|)*R ≤ K) :
    axisPhaseRadius p φ a s₀ R ≤ exp (2*K)*exp (v*((a:ℝ)-s₀)) := by
  rw [axisPhaseRadius,← exp_add]
  apply exp_le_exp.mpr
  have h := Complex.re_le_norm (p-(v:ℂ))
  rw [Complex.sub_re,Complex.ofReal_re] at h
  have ht : 0 ≤ (a:ℝ)-s₀+1 := by linarith
  have h₁ := mul_le_mul_of_nonneg_right h ht
  have h₂ := mul_le_mul_of_nonneg_left (show (a:ℝ)-s₀+1 ≤ a+1 by linarith) (norm_nonneg (p-(v:ℂ)))
  linarith only [h₁.trans (h₂.trans hp),hR,hv]

theorem gapSum_eq {v : ℝ} (hv : v < 0) (a b : ℕ) :
    gapSum v a b = (1-exp v^(b-a))/(1-exp v) := by
  unfold gapSum
  rw [geom_sum_eq (exp_lt_one_iff.mpr hv).ne]
  have h := (exp_lt_one_iff.mpr hv).ne
  have h' : 1-exp v ≠ 0 := sub_ne_zero.mpr h.symm
  have h'' : exp v-1 ≠ 0 := sub_ne_zero.mpr h
  field_simp
  ring

theorem gapSum_le {a b : ℕ} {v w A C : ℝ} (hw : w < 0) (hv : v < 0)
    (hvw : 2*v ≤ w) (hwidth : (1-exp w)⁻¹ ≤ C*A) :
    gapSum w a b ≤ 2*C*A*(1-exp v^(b-a)) := by
  have he : (exp v)^2 ≤ exp w := by
    rw [sq,← exp_add]
    exact exp_le_exp.mpr (by linarith only [hvw])
  have hh := pow_le_pow_left₀ (sq_nonneg (exp v)) he (b-a)
  rw [pow_right_comm] at hh
  have hQ : (1-exp w^(b-a)) ≤ 2*(1-exp v^(b-a)) := by
    have hN := sq_nonneg (1-exp v^(b-a))
    nlinarith only [hh,hN]
  rw [gapSum_eq hw,div_eq_mul_inv]
  have hL : 0 ≤ (1-exp w)⁻¹ := inv_nonneg.mpr (sub_pos.mpr (exp_lt_one_iff.mpr hw)).le
  have hR : 0 ≤ 2*(1-exp v^(b-a)) := mul_nonneg (by norm_num)
    (sub_nonneg.mpr (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr hv.le)))
  exact (mul_le_mul hQ hwidth hL hR).trans_eq (by ring)

theorem axisPhaseRadius_mul_gap_le_omega (q : Configuration r) {p : ℂ}
    {φ v s₀ R K C : ℝ} (hv : v < 0) (hs₀ : 0 ≤ s₀) (hs : s₀ ≤ q.a)
    (hp : ‖p-(v:ℂ)‖*((q.a:ℝ)+1) ≤ K) (hR : (‖p‖+|φ|)*R ≤ K)
    (hhead : p.re < 0) (hvw : 2*v ≤ p.re) (hwidth : (1-exp p.re)⁻¹ ≤ C*q.aScale)
    :
    axisPhaseRadius p φ q.a s₀ R*gapSum p.re q.a q.b ≤ 2*C*exp (2*K)*omega q v s₀ := by
  refine (mul_le_mul (axisPhaseRadius_le hv hs₀ hs hp hR) (gapSum_le hhead hv hvw hwidth)
    (sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq ?_
  unfold omega
  ring

private theorem degree_sum_eq (v : ℝ) (hv : v < 0) {a b : ℕ} (hab : a ≤ b) :
    (∑ h ∈ Ico (a+1) (b+1), exp v^h) = exp v^(a+1)*gapSum v a b := by
  rw [geometric_shell_sum (exp_lt_one_iff.mpr hv).ne hab,gapSum_eq hv,mul_div_assoc]

theorem shellGeomMass_le_axis (q : Configuration r) (p : Fin (r+2) → ℂ)
    (φ : Fin (r+2) → ℝ) (ξ : ℂ) {s₀ R : ℝ} (hs₀ : 0 ≤ s₀) (hR : 0 ≤ R)
    (hp₀ : (p 0).re < 0) (hr : ∀ i : Fin (r+1), tailRatio (fun i => (p i).re) i < 1) :
    shellGeomMass (fun i => (p i).re) q.a q.b ξ.re ≤
      exp ξ.re*tailVolume (fun i => (p i).re) *
        (axisPhaseRadius (p 0) (φ 0) q.a s₀ R*gapSum (p 0).re q.a q.b) := by
  have hv : 0 ≤ tailVolume (fun i => (p i).re) :=
    prod_nonneg fun i _ => inv_nonneg.mpr (sub_pos.mpr (hr i)).le
  have h : exp (p 0).re^(q.a+1) ≤ axisPhaseRadius (p 0) (φ 0) q.a s₀ R := by
    rw [← exp_nat_mul,axisPhaseRadius,exp_le_exp]
    push_cast
    have hh := mul_nonneg (add_nonneg (norm_nonneg (p 0)) (abs_nonneg (φ 0))) hR
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg hp₀.le hs₀,hh]
  unfold shellGeomMass
  rw [degree_sum_eq _ hp₀ q.a_le_b]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h
    (sum_nonneg fun _ _ => by positivity)) (mul_nonneg (exp_pos _).le hv))
  apply le_of_eq
  ring

def phaseWeight (v φ : Fin (r+2) → ℝ) (b : ℕ) (s₀ R : ℝ) : ℝ :=
  |φ 0| *((b:ℝ)+s₀+R) +
    ∑ i : Fin (r+1), tailRatio v i/(1-tailRatio v i)*|φ i.succ|

theorem complexInsertion_phase_le (q : Configuration r) (p : Fin (r+2) → ℂ)
    (φ : Fin (r+2) → ℝ) (s ξ : ℂ)
    {s₀ R A B : ℝ} (hs₀ : 0 ≤ s₀) (hR : 0 ≤ R) (hs : ‖s-(s₀:ℂ)‖ ≤ R)
    (hp₀ : (p 0).re < 0)
    (hr : ∀ i : Fin (r+1), tailRatio (fun i => (p i).re) i < 1)
    (hsmallA : axisPhaseRadius (p 0) (φ 0) q.a s₀ R ≤ 1/2)
    (hsmallB : exp ξ.re*exp (p 0).re^(q.a+1) ≤ 1/2)
    (hA : axisPhaseRadius (p 0) (φ 0) q.a s₀ R*gapSum (p 0).re q.a q.b ≤ A)
    (hB : exp ξ.re*tailVolume (fun i => (p i).re) ≤ B) :
    ‖complexInsertion q.a q.b (move p φ) s ξ-complexInsertion q.a q.b p s ξ‖ ≤
      (8+4*B)*A*phaseWeight (fun i => (p i).re) φ q.b s₀ R := by
  let W := axisPhaseRadius (p 0) (φ 0) q.a s₀ R
  let G := gapSum (p 0).re q.a q.b
  let v := fun i => (p i).re
  let M := shellGeomMass v q.a q.b ξ.re
  let P := phaseWeight v φ q.b s₀ R
  have hT (i : Fin (r+1)) : 0 ≤ tailRatio v i/(1-tailRatio v i)*|φ i.succ| :=
    mul_nonneg (div_nonneg (by unfold tailRatio; positivity) (sub_pos.mpr (hr i)).le) (abs_nonneg _)
  have hP : 0 ≤ P := add_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) (sum_nonneg fun i _ => hT i)
  have hg : 0 ≤ W*G := mul_nonneg (axisPhaseRadius_nonneg _ _ _ _ _) (sum_nonneg fun _ _ => by positivity)
  have hA₀ : 0 ≤ A := hg.trans hA
  have hB₀ : 0 ≤ B := (mul_nonneg (exp_pos _).le
    (prod_nonneg fun i _ => inv_nonneg.mpr (sub_pos.mpr (hr i)).le)).trans hB
  have hM : M ≤ B*A :=
    (shellGeomMass_le_axis q p φ ξ hs₀ hR hp₀ hr).trans (mul_le_mul hB hA hg hB₀)
  have haxis := axisInsertion_phase_le q.a_le_b (p 0) (φ 0) hp₀ hs₀ hR hs hsmallA
  have hcolor := colorInsertion_phase_le q.a_le_b p φ ξ hr hp₀ hsmallB
  have ha : (8*|φ 0| *((q.b:ℝ)+s₀+R)*W*G) ≤ 8*A*P := by
    have hh : |φ 0| *((q.b:ℝ)+s₀+R) ≤ P := le_add_of_nonneg_right (sum_nonneg fun i _ => hT i)
    have h := mul_le_mul hh hA hg hP
    linarith only [mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 8),
      show 8*(|φ 0| *((q.b:ℝ)+s₀+R)*(W*G)) = 8*|φ 0| *((q.b:ℝ)+s₀+R)*W*G by ring,
      show 8*(P*A)=8*A*P by ring]
  have hc : 4*M*((q.b:ℝ)*|φ 0|+∑ i : Fin (r+1), tailRatio v i/(1-tailRatio v i)*|φ i.succ|) ≤
      4*(B*A)*P := by
    have h₁ : 0 ≤ (q.b:ℝ)*|φ 0|+∑ i : Fin (r+1), tailRatio v i/(1-tailRatio v i)*|φ i.succ| :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (sum_nonneg fun i _ => hT i)
    have h₂ : (q.b:ℝ)*|φ 0|+∑ i : Fin (r+1), tailRatio v i/(1-tailRatio v i)*|φ i.succ| ≤ P := by
      unfold P phaseWeight
      apply add_le_add_left
      rw [mul_comm (q.b:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith only [hs₀,hR]) (abs_nonneg _)
    rw [mul_assoc (4:ℝ),mul_assoc (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hM h₂ h₁ (mul_nonneg hB₀ hA₀)) (by norm_num)
  unfold complexInsertion complexCountInsertion
  change ‖axisInsertion q.a q.b (move p φ 0) s - colorInsertion q.a q.b (move p φ) ξ -
    (axisInsertion q.a q.b (p 0) s - colorInsertion q.a q.b p ξ)‖ ≤ _
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add (haxis.trans ha) (hcolor.trans hc)).trans_eq (by ring))

end
end Foulkes.FixedScale.Transition.EmptySign
