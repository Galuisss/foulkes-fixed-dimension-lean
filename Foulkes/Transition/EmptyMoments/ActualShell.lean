import Foulkes.Transition.EmptyMoments.ShellWindow
import Foulkes.FixedScale.ShiftSparse.PowerBounds

namespace Foulkes.FixedScale.Transition.EmptyMoments

open Finset Filter Topology Real Spatial

noncomputable section
variable {r : ℕ}

/-- Along the transition sequence a polynomially shrinking complex
spatial disk preserves the shell scale and its logarithmic color factor. -/
theorem eventually_actual_shell_window (q : CaseSequence r) (x : ℕ → Sample r)
    (ha : Tendsto (fun t ↦ (q t).a) atTop atTop) (hn : ∀ t, (q t).Normal)
    (hR : UpperBound (fun t ↦ (q t).scale) (fun t ↦ (q t).a))
    (hH : UpperBound (fun t ↦ (q t).hScale) (fun t ↦ log (q t).a))
    (hHoriz : Tendsto (fun t ↦ (q t).hScale) atTop atTop)
    {C τ : ℝ} (hC : 0 < C) (hτ : 0 < τ)
    (hV : ∀ᶠ t in atTop, volume (x t).z.v ≤ C*(q t).scale)
    (hLoad : ∀ᶠ t in atTop, (q t).m ≤ (x t).w 0)
    (hHeadWidth : ∀ᶠ t in atTop, width (x t).z.v 0 ≤ C*(q t).aScale) :
    ∃ D > 0, ∀ᶠ n in atTop, ∀ ν : Fin (r+2) → ℝ,
      (∀ i, |ν i-(x n).z.v i| ≤ EmptyComplex.slack (x n).z.v i/4) →
      ∀ ρ : ℝ, ρ ≤ min (1/8) (((q n).a:ℝ)^(-τ)) →
      ∀ p ∈ EmptyComplex.actualDisk (x n).z.v ν ρ,
        (p 0).re < 0 ∧ (∀ i : Fin (r+1), (p i.succ).re < (p 0).re) ∧
        exp (p 0).re^((q n).a+1) ≤ 1/4 ∧ exp (((q n).b:ℝ)*((p 0).re-ν 0)) ≤ exp 1 ∧
        (∏ i : Fin (r+1), (1-exp ((p i.succ).re-(p 0).re))⁻¹) ≤ D*log (q n).a := by
  obtain ⟨D,hD,hD'⟩ := eventually_color_ratio_prod_le_log q x hn hR hH hC hV hLoad
  obtain ⟨E,hE,hE'⟩ := hR
  obtain ⟨F,hF,hF'⟩ := hH
  let G := 2*C^2*E*F
  let B := F+(r+1:ℝ)*(E*F)^2
  have hG : 0 < G := by unfold G; positivity
  have hB : 0 < B := by unfold B; positivity
  have ha' := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  have hlog := tendsto_log_atTop.comp ha'
  have hLong := ShiftSparse.log_div_power_zero ha' (by norm_num : (0:ℝ) < 1/2)
  have hPert := ShiftSparse.log_power_div_power_zero ha' (p:=2) hτ
  have hColorBounds := eventually_pow_le_aScale q ha hn ⟨F,hF,hF'⟩ (ε:=1/2) (by norm_num)
  refine ⟨D,hD,?_⟩
  filter_upwards [hD',hE',hF',hV,hLoad,hHeadWidth,hColorBounds,hlog.eventually_ge_atTop 1,
    hHoriz.eventually_ge_atTop (2*C*log 4),
    hLong.eventually (gt_mem_nhds (show 0 < 1/(16*C*G) by positivity)),
    hPert.eventually (gt_mem_nhds (show 0 < 1/(2*C*B) by positivity))]
    with n hd he hf hv hload hHead hAs hlog hHorz hLong hPert
  let s := q n
  let v := (x n).z.v
  let I := s.aScale
  have hI : 0 < I := div_pos (s.normal_m_pos (hn n)) s.scale_pos
  have hColor := (colorScale_le_of_scale_le (hn n) he).trans (mul_le_mul_of_nonneg_left hf hE.le)
  have hRefWidth : I ≤ 2*C*(width v 0-1) := by
    have ht := hload.trans ((x n).z.upper 0)
    refine (div_le_iff₀ s.scale_pos).mpr (ht.trans ?_)
    have h := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*(width (x n).z.v 0-1) from
      mul_nonneg (by norm_num) (sub_nonneg.mpr (width_ge (x n).z.neg 0)))
    exact h.trans_eq (by ring)
  have hSlack : slack v 0 ≤ 2*C/I := by
    have hW : I ≤ 2*C*width v 0 := by linarith only [hRefWidth,hC]
    have hh := div_le_div_of_nonneg_left (show 0 ≤ 2*C by positivity) hI hW
    rw [show (2*C)/(2*C*width v 0) = slack v 0 by
      rw [← div_div,div_self (show 2*C ≠ 0 by positivity),one_div,width,inv_inv]; rfl] at hh
    exact hh
  have hShort (i : Fin (r+1)) : width v i.succ ≤ G*log s.a := by
    have hW := reference_colorWidthProd_le s v (x n).z.neg (s.normal_m_pos (hn n)) hv (hload.trans ((x n).z.upper 0))
    have hW' : width v i.succ ≤ ∏ j : Fin (r+1), width v j.succ := by
      rw [← mul_prod_erase _ _ (mem_univ i)]
      exact le_mul_of_one_le_right (zero_le_one.trans (width_ge (x n).z.neg _))
        (one_le_prod₀ fun j _ ↦ width_ge (x n).z.neg _)
    have he : 2*C^2*s.scale^2/s.m = 2*C^2*colorScale s := by
      unfold colorScale Configuration.aScale
      simp only [div_div_eq_mul_div]
      ring
    refine hW'.trans (hW.trans (he.le.trans ?_))
    exact (mul_le_mul_of_nonneg_left hColor (by positivity)).trans_eq (by unfold G s; ring)
  have hShortSep (i : Fin (r+1)) : v i.succ ≤ 8*v 0 := by
    have hA : (s.a:ℝ)^(1/2:ℝ) ≤ I := by norm_num at hAs; exact hAs.1
    have hLog : 16*C*G*log s.a ≤ (s.a:ℝ)^(1/2:ℝ) := by
      have hh := (div_le_iff₀ (rpow_pos_of_pos s.a_pos (1/2:ℝ))).mp hLong.le
      change log s.a ≤ (1/(16*C*G))*(s.a:ℝ)^(1/2:ℝ) at hh
      exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 16*C*G)).trans_eq (by field_simp [hC.ne',hG.ne'])
    have hW : 8*width v i.succ ≤ width v 0-1 := by
      have h := mul_le_mul_of_nonneg_left (hShort i) (show 0 ≤ 16*C by positivity)
      have hh : 16*C*width v i.succ ≤ 2*C*(width v 0-1) := h.trans (by
        linarith only [hLog,hA,hRefWidth])
      apply le_of_mul_le_mul_left _ (show 0 < 2*C by positivity)
      linarith only [hh]
    have hNeg : 0 < -v 0 := neg_pos.mpr ((x n).z.neg 0)
    have hUp := (mul_le_mul_of_nonneg_left hW hNeg.le).trans (width_upper (x n).z.neg 0)
    have hLow := width_lower (x n).z.neg i.succ
    apply le_of_mul_le_mul_right _ ((x n).z.width_pos i.succ)
    linarith only [hUp,hLow]
  have hWidth : (s.b:ℝ)/I ≤ B*(log s.a)^2 := by
    have hl : 1 ≤ log s.a := hlog
    have hh := width_div_aScale_le (hn n)
    have hc := pow_le_pow_left₀ (zero_le_one.trans (one_le_colorScale (hn n))) hColor 2
    have hh' := mul_le_mul_of_nonneg_left hc (show 0 ≤ (r+1:ℝ) by positivity)
    have hfl := mul_le_mul_of_nonneg_left hl (mul_nonneg hF.le (zero_le_one.trans hl))
    unfold B
    nlinarith only [hh,hh',hfl,hf]
  have hCap : 2*C*B*(log s.a)^2 ≤ (s.a:ℝ)^τ := by
    have hh := (div_le_iff₀ (rpow_pos_of_pos s.a_pos τ)).mp hPert.le
    change (log s.a)^(2:ℝ) ≤ (1/(2*C*B))*(s.a:ℝ)^τ at hh
    rw [rpow_ofNat] at hh
    exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*C*B by positivity)).trans_eq (by field_simp [hC.ne',hB.ne'])
  intro ν hν ρ hρ p hp
  have hcl := EmptyComplex.actualDisk_subset_closedDisk (x n).z.neg (hρ.trans (min_le_left _ _)) hp
  have hHalf := EmptyComplex.realPart_le_half (x n).z.neg hν hcl
  have hUp (i : Fin (r+2)) : (p i).re ≤ inflate v i := by
    have h := (Complex.re_le_norm (p i-(ν i:ℂ))).trans (hcl i)
    rw [Complex.sub_re,Complex.ofReal_re] at h
    have he := (le_abs_self _).trans (hν i)
    have hl : 0 ≤ 1-exp (v i) := sub_nonneg.mpr (exp_le_one_iff.mpr ((x n).z.neg i).le)
    change (p i).re-ν i ≤ 1/8*(1-exp (v i)) at h
    change ν i-v i ≤ (1-exp (v i))/4 at he
    unfold inflate slack
    linarith only [h,he,hl]
  have hAxisLower : 3*v 0/2 ≤ (p 0).re := by
    have hh := Complex.re_le_norm (-(p 0-(ν 0:ℂ)))
    rw [Complex.neg_re,norm_neg,Complex.sub_re,Complex.ofReal_re] at hh
    have hh := hh.trans (hcl 0)
    have hv := (neg_le_abs _).trans (hν 0)
    have he := EmptyComplex.slack_le_neg v 0
    have hν₀ : -(ν 0-v 0) ≤ EmptyComplex.slack v 0/4 := hv
    have hp₀ : -((p 0).re-ν 0) ≤ (1/8:ℝ)*EmptyComplex.slack v 0 := hh
    have hn₀ : v 0 < 0 := (x n).z.neg 0
    linarith only [hp₀,hν₀,he,hn₀]
  have hSep (i : Fin (r+1)) : (p i.succ).re/2 ≤ (p 0).re := by
    linarith only [hHalf i.succ,hShortSep i,hAxisLower,(x n).z.neg 0]
  have hpNeg := (hUp 0).trans_lt (inflate_neg (x n).z.neg 0)
  have hExp : exp (p 0).re^(s.a+1) ≤ 1/4 := by
    have hW := (width_lower (x n).z.neg 0).trans (mul_le_mul_of_nonneg_left hHead (neg_nonneg.mpr ((x n).z.neg 0).le))
    have hH : log 4 ≤ (-v 0)*(s.a:ℝ)/2 := by
      unfold Configuration.hScale at hHorz
      change 2*C*log 4 ≤ (s.a:ℝ)/I at hHorz
      have h := (le_div_iff₀ hI).mp hHorz
      have hh := mul_le_mul_of_nonneg_right hW (log_nonneg (show (1:ℝ) ≤ 4 by norm_num))
      nlinarith only [h,hh,mul_le_mul_of_nonneg_left h (neg_nonneg.mpr ((x n).z.neg 0).le)]
    rw [← exp_nat_mul,one_div,← exp_log (show (0:ℝ) < 4 by norm_num),← exp_neg]
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hHalf 0) (Nat.cast_nonneg (α:=ℝ) (s.a+1))
    push_cast at h ⊢
    linarith only [h,hH,(x n).z.neg 0]
  have hShift : exp ((s.b:ℝ)*((p 0).re-ν 0)) ≤ exp 1 := by
    have hh := (Complex.re_le_norm (p 0-(ν 0:ℂ))).trans (hp 0).le
    rw [Complex.sub_re,Complex.ofReal_re] at hh
    change (p 0).re-ν 0 ≤ ρ*slack v 0 at hh
    have he := hρ.trans (min_le_right _ _)
    have hS := (mul_le_mul_of_nonneg_right he (slack_pos (x n).z.neg 0).le).trans
      (mul_le_mul_of_nonneg_left hSlack (rpow_nonneg s.a_pos.le _))
    have ht := mul_le_mul_of_nonneg_left (hh.trans hS) (Nat.cast_nonneg (α:=ℝ) s.b)
    have he : (s.b:ℝ)*((s.a:ℝ)^(-τ)*(2*C/I)) = (2*C*((s.a:ℝ)^(-τ)))*((s.b:ℝ)/I) := by ring
    rw [he] at ht
    have hu : 2*C*B*(log s.a)^2/(s.a:ℝ)^τ ≤ 1 :=
      (div_le_iff₀ (rpow_pos_of_pos s.a_pos τ)).mpr (by simpa only [one_mul] using hCap)
    rw [div_eq_mul_inv,← rpow_neg s.a_pos.le] at hu
    refine exp_le_exp.mpr (ht.trans ?_)
    exact ((mul_le_mul_of_nonneg_left hWidth (show 0 ≤ 2*C*(s.a:ℝ)^(-τ) by positivity)).trans_eq (by ring)).trans hu
  exact ⟨hpNeg,fun i ↦ by linarith only [hSep i,hpNeg],hExp,hShift,hd p hUp hSep⟩

end
end Foulkes.FixedScale.Transition.EmptyMoments
