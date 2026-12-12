import Foulkes.FixedScale.LargeBox.Cubic

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Foulkes.Finite Real
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A : ℝ}
    (ψ : ℝ) (φ : Fin (r+3) → ℝ)

theorem centered_loss : ‖Complex.exp (z.centeredLog ψ φ)‖ ≤ exp (-z.loss ψ φ/4) := by
  rw [z.centered_factorization,norm_mul,Complex.norm_exp]
  have he (x : ℝ) : (-(Complex.I * (x:ℂ))).re = 0 := by simp
  rw [he,exp_zero,mul_one,norm_prod,loss,← sum_neg_distrib,sum_div,Real.exp_sum]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro α _
  have hp := exp_lt_one_iff.mpr (z.eqs.2.1 α)
  rw [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,norm_eq_abs,
    abs_of_pos (sub_pos.mpr hp)]
  exact geometric_modulus (exp_pos _).le hp _

theorem phaseBound_pos : 0 < phaseBound r := by unfold phaseBound; positivity

def central := ∀ i, (z.width i:ℝ)*|φ i.succ| ≤ 8

theorem central_diagonal (h : z.central φ) :
    z.diagonal ψ φ ≤ 576*z.phaseSize ψ φ := by
  rw [diagonal,phaseSize,mul_add,mul_sum]
  refine add_le_add (by linarith only [sq_nonneg ψ]) ?_
  apply sum_le_sum
  intro i _
  have hx : (z.width i:ℝ)*|φ i.succ| ≤ 8*min 1 ((z.width i:ℝ)*|φ i.succ|) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
    exact le_min (by simpa using h i) (by linarith only [show 0 ≤ (z.width i:ℝ)*|φ i.succ| by positivity])
  have hp : |z.span i * φ i.succ| ≤ 24*min 1 ((z.width i:ℝ)*|φ i.succ|) := by
    rw [abs_mul,abs_of_pos (z.span_pos i)]
    linarith only [hx,mul_le_mul_of_nonneg_right (z.span_width i) (abs_nonneg (φ i.succ))]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs,mul_pow (24:ℝ)] at hh
  rw [mul_left_comm (576:ℝ)]
  exact mul_le_mul_of_nonneg_left (by norm_num at hh; exact hh) (z.odds_pos i).le

theorem outer_deficit (h : ¬z.central φ) (hs : ∀ i, |φ i| ≤ π) :
    1/2 ≤ z.phaseSize ψ φ := by
  unfold central at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hc : 2 < z.width i := by
    by_contra! hw
    have hw' : (z.width i:ℝ) ≤ 2 := by exact_mod_cast hw
    linarith only [hi,pi_lt_four,hs i.succ,
      mul_le_mul_of_nonneg_right hw' (abs_nonneg (φ i.succ))]
  have hcap : 1 ≤ z.cap i := by unfold width at hc; omega
  have hn := z.n_pos
  have hl : (1:ℝ) ≤ weight x i.succ / (2*n) :=
    (show (1:ℝ) ≤ z.cap i by exact_mod_cast hcap).trans
      (Nat.floor_le (div_nonneg (weight_pos x _).le (by positivity)))
  rw [le_div_iff₀ (by positivity)] at hl
  have ho : 1/2 ≤ z.odds i :=
    (le_div_iff₀ (add_pos (weight_pos _ _) hn)).mpr (by linarith only [hl,hn])
  refine le_trans ?_ (le_add_of_nonneg_of_le (sq_nonneg ψ)
    (single_le_sum (f:=fun j => z.odds j * min 1 ((z.width j:ℝ)*|φ j.succ|)^2)
      (fun j _ => mul_nonneg (z.odds_pos _).le (sq_nonneg _)) (mem_univ i)))
  rw [min_eq_left (by linarith only [hi]),one_pow,mul_one]
  exact ho

def damping (r : ℕ) (A : ℝ) := (2304*A*phaseBound r)⁻¹

theorem damping_pos (hA : 1 ≤ A) : 0 < damping r A := by
  have := zero_lt_one.trans_le hA
  have := phaseBound_pos (r:=r)
  unfold damping; positivity

theorem decay_estimate (h : z.Regular A) (hφ : φ 0 = 0) (hs : ∀ i, |φ i| ≤ π) (hψ : |ψ| ≤ π)
    {w : ℝ} (hw : w ≤ 576*z.phaseSize ψ φ) :
    ‖Complex.exp (z.centeredLog ψ φ)‖ ≤ exp (-damping r A * n * w) := by
  have hA := zero_lt_one.trans_le h.one
  have hB := phaseBound_pos (r:=r)
  have hp : 0 ≤ z.phaseSize ψ φ := add_nonneg (sq_nonneg _) (sum_nonneg
    fun i _ => mul_nonneg (z.odds_pos i).le (sq_nonneg _))
  refine (z.centered_loss ψ φ).trans (exp_le_exp.mpr ?_)
  rw [damping,neg_mul,neg_mul,neg_div,neg_le_neg_iff,mul_assoc,inv_mul_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right h.count hp,mul_le_mul_of_nonneg_left (z.phase_loss ψ φ hφ hs hψ) hA.le]

end
end Foulkes.FixedScale.LargeBox.Saddle
