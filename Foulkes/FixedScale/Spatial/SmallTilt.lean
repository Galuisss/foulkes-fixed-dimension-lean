import Foulkes.FixedScale.Spatial.Mean

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology
noncomputable section
variable {r d : ℕ} {w : Fin (r+2) → ℝ} {u M R ε : ℝ}

namespace Saddle
variable (z : Saddle d w u)

theorem scaled_lower (hw : 2^(r+3) < w 0) (i) :
    (width z.v i-1)*(exp u*volume z.v) ≤ lowerConstant r 0 * w i := by
  have ht := z.lower hw (M:=-u) (by simp) i
  have he : exp u*lowerConstant r (-u) = lowerConstant r 0 := by
    rw [lowerConstant,lowerConstant,neg_neg,show u-2-((r:ℝ)+3)=u+(-0-2-((r:ℝ)+3)) by ring,
      exp_add]
    field_simp
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_left ht (exp_pos u).le]

theorem scaled_head (hw : 2^(r+3) < w 0) (hs : Scale w R) :
    exp u * width z.v 0 ≤ 1+lowerConstant r 0*2^(r+2)*w 0/R := by
  have ht := z.scaled_lower hw 0
  have hl := z.scale_le hs
  have he := exp_le_one_iff.mpr z.count
  rw [add_comm (1:ℝ),← sub_le_iff_le_add,le_div_iff₀ hs.pos]
  linarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg (exp_pos u).le
    (sub_nonneg.mpr (width_ge z.neg 0))),
    mul_le_mul_of_nonneg_right he hs.pos.le,
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2:ℝ)^(r+2))]

theorem scaled_volume (hw : 2^(r+3) < w 0) (hs : Scale w R) (hε : 0 < ε)
    (hsmall : exp u*(1+lowerConstant r 0/ε)^(r+2) ≤ ε) :
    exp u*volume z.v ≤ ε*R := by
  by_contra! hg
  have he (i) : width z.v i ≤ (1+lowerConstant r 0/ε) * max 1 (w i/R) := by
    have ht : width z.v i - 1 ≤ (lowerConstant r 0/ε) * (w i/R) := by
      rw [div_mul_div_comm,le_div_iff₀ (mul_pos hε hs.pos)]
      exact (mul_le_mul_of_nonneg_left hg.le (sub_nonneg.mpr (width_ge z.neg i))).trans
        (z.scaled_lower hw i)
    have ha := lowerConstant_pos r 0
    linarith only [ht,le_max_left (1:ℝ) (w i/R),
      mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) (w i/R)) (div_pos ha hε).le]
  have ht := prod_le_prod₀ (s:=univ) (fun i _ => zero_le_one.trans (width_ge z.neg i))
    (fun i _ => he i)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← sizeProduct,← hs.eq] at ht
  exact hg.not_ge ((mul_le_mul_of_nonneg_left ht (exp_pos u).le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hsmall hs.pos.le))

theorem mean_small (hw : 2^(r+3) < w 0) (hs : Scale w R) (hε : 0 < ε)
    (hsmall : exp u*(1+lowerConstant r 0/ε)^(r+2) ≤ ε) :
    z.countMean ≤ (r+2:ℝ)*(1+lowerConstant r 0*2^(r+2)*w 0/R)*log (2*((d:ℝ)+1)) +
      2^(r+2)*(ε*R)*2 := by
  refine z.count_upper.trans ?_
  have ht := z.scaled_head hw hs
  have h₁ := width_ge z.neg 0
  have h₂ := z.width_le 0
  rw [mul_add]
  apply add_le_add
  · rw [← mul_assoc,mul_left_comm (exp u)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity))
      (log_le_log (by linarith) (by linarith)) (log_nonneg (by linarith))
      (mul_nonneg (by positivity) ((mul_nonneg (exp_pos _).le (zero_le_one.trans h₁)).trans ht))
  · linarith only [mul_le_mul_of_nonneg_left (z.scaled_volume hw hs hε hsmall)
      (by positivity : 0 ≤ (2:ℝ)^(r+2))]

theorem exists_low_tilt (r : ℕ) (hε : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ exp (-M)*(1+lowerConstant r 0/ε)^(r+2) ≤ ε := by
  have hh := lowerConstant_pos r 0
  let K := (1+lowerConstant r 0/ε)^(r+2)
  have hk : 0 < K := by unfold K;positivity
  refine ⟨max 1 (-log (ε/K)),le_max_left _ _,(le_div_iff₀ hk).mp ?_⟩
  rw [← le_log_iff_exp_le (div_pos hε hk)]
  exact neg_le.mpr (le_max_right _ _)

end Saddle
end
end Foulkes.FixedScale.Spatial
