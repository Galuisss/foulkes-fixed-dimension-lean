import Foulkes.Transition.EmptySign.Basic

namespace Foulkes.FixedScale.Transition.EmptySign

open Finset Real Filter Topology
noncomputable section

variable {r : ℕ}

/-- The real count equation and its admissible range at the mixed saddle. -/
structure CountPoint (q : Configuration r) (w : Fin (r+2) → ℝ) (θ s ξ : ℝ) : Prop where
  neg : ∀ i, w i < 0
  tilt : ξ ≤ 0
  mix : θ ∈ Set.Icc 0 1
  low : 0 ≤ s
  high : s < (q.a:ℝ)+1
  count : s = interpolatedCountMean q.a q.b (fun i => exp (w i)) θ ξ

private theorem colorRatio_eq (w : Fin (r+2) → ℝ) (i : Fin (r+1)) :
    colorRatios (Fin.cons 0 w) i = exp (w i.succ)/exp (w 0) := by
  simp only [colorRatios,Fin.cons_succ,exp_sub]

theorem color_lt_head_of_ratio_le {w : Fin (r+2) → ℝ} {ρ : ℝ} (hρ : ρ < 1)
    (hw : ∀ i : Fin (r+1), exp (w i.succ) ≤ ρ*exp (w 0)) (i : Fin (r+1)) :
    w i.succ < w 0 :=
  exp_lt_exp.mp ((hw i).trans_lt (mul_lt_of_lt_one_left (exp_pos _) hρ))

private theorem eventually_medium_lower_of_limit (q : CaseSequence r)
    (w : ℕ → Fin (r+2) → ℝ) (θ s ξ : ℕ → ℝ)
    {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (ha : Tendsto (fun t => (q t).a) atTop atTop)
    (hX : Tendsto (fun t => exp (w t 0)) atTop (𝓝 1))
    (hZ : Tendsto (fun t => exp (ξ t)) atTop (𝓝 1))
    (hcut : Tendsto (fun t => exp (w t 0)^(q t).a) atTop (𝓝 0))
    (hpoint : ∀ᶠ t in atTop, CountPoint (q t) (w t) (θ t) (s t) (ξ t))
    (hcolor : ∀ᶠ t in atTop, m ≤ exp (w t 1) ∧
      ∀ i : Fin (r+1), exp (w t i.succ) ≤ ρ*exp (w t 0))
    (P : Fin (r+1) → ℝ) (hP : ∀ i, Tendsto (fun t => exp (w t i.succ)) atTop (𝓝 (P i))) :
    ∀ᶠ t in atTop, (m^2/2)*scale (w t 0) (q t).a (q t).b (s t) ≤
      insertion (q t).a (q t).b (w t) (s t) (ξ t) := by
  let σ := √ρ
  have hσq : σ^2 = ρ := sq_sqrt hρ
  have hσ : 0 ≤ σ := sqrt_nonneg _
  have hσ' : σ < 1 := by
    unfold σ
    exact (sqrt_lt_sqrt hρ hρ').trans_eq sqrt_one
  let Q (t : ℕ) (i : Fin (r+1)) := exp (w t i.succ)
  let X (t : ℕ) := exp (w t 0)
  let Z (t : ℕ) := exp (ξ t)
  have hXm : ∀ᶠ t in atTop, 0 < X t ∧ X t < 1 :=
    hpoint.mono fun t ht => ⟨exp_pos _,exp_lt_one_iff.mpr (ht.neg 0)⟩
  have hZm : ∀ᶠ t in atTop, 0 ≤ Z t ∧ Z t ≤ 1 :=
    hpoint.mono fun t ht => ⟨(exp_pos _).le,exp_le_one_iff.mpr ht.tilt⟩
  have hQm : ∀ᶠ t in atTop, (∀ i, 0 ≤ Q t i) ∧ (∀ i, Q t i ≤ σ^2*X t) :=
    hcolor.mono fun t ht => ⟨fun _ => (exp_pos _).le,fun i => by rw [hσq]; exact ht.2 i⟩
  have hQρ : ∀ᶠ t in atTop, (∀ i, 0 ≤ Q t i) ∧ (∀ i, Q t i ≤ σ^2) := by
    filter_upwards [hQm,hXm] with t ht hx
    exact ⟨ht.1,fun i => (ht.2 i).trans (mul_le_of_le_one_right (sq_nonneg σ) hx.2.le)⟩
  have hP₀ (i) : 0 ≤ P i := le_of_tendsto_of_tendsto' tendsto_const_nhds (hP i)
    (fun t => (exp_pos _).le)
  have hP₁ (i) : P i ≤ σ^2 := le_of_tendsto (hP i) (hQρ.mono fun t ht => ht.2 i)
  have hPm : m ≤ P 0 := le_of_tendsto_of_tendsto tendsto_const_nhds (hP 0) (by
    exact hcolor.mono fun t ht => ht.1)
  have hbl : Tendsto (fun t => (q t).b) atTop atTop :=
    tendsto_atTop_mono (fun t => (q t).a_le_b) ha
  have hcutb : Tendsto (fun t => (X t)^(q t).b) atTop (𝓝 0) := by
    apply squeeze_zero' (hXm.mono fun t ht => pow_nonneg ht.1.le _) _ hcut
    exact hXm.mono fun t ht => pow_le_pow_of_le_one ht.1.le ht.2.le (q t).a_le_b
  have hmean (d : ℕ → ℕ) (hd : Tendsto d atTop atTop)
      (hpow : Tendsto (fun t => X t^d t) atTop (𝓝 0)) :
      Tendsto (fun t => (-w t 0)*positiveCountMean (d t) (fun i => exp (w t i)) (ξ t))
        atTop (𝓝 (mediumColorLimit P)) := by
    apply (tendsto_spaced_mediumColorMean hσ hσ' P hP₀ hP₁ Q X Z d hP hX hZ hd hpow
      hXm hQm hZm).congr'
    filter_upwards [hpoint] with t ht
    have he := positiveCountMean_eq_mesh (d t) (Fin.cons 0 (w t)) rfl (fun i => ht.neg i) ht.tilt
    simp only [Fin.cons_succ, Color.size] at he
    simp only [mediumColorMean,X,Q,Z,log_exp,← he]
  have hc := tendsto_interpolated_count_spacing (fun t => (q t).a) (fun t => (q t).b)
    (fun t => w t 0) θ ξ s (fun t i => exp (w t i))
    (hmean _ ha hcut) (hmean _ hbl hcutb)
    (hpoint.mono fun _ ht => ht.mix) (hpoint.mono fun _ ht => ht.count)
  let E := exp (mediumColorLimit P)
  let B := ∏ i : Fin (r+1), (1-P i)⁻¹
  have hP' (i) : P i < 1 := (hP₁ i).trans_lt (hσq ▸ hρ')
  have hE : 0 < E := exp_pos _
  have hB : 0 < B := prod_pos fun i _ => inv_pos.mpr (sub_pos.mpr (hP' i))
  have hEt : Tendsto (fun t => exp (-(w t 0*s t))) atTop (𝓝 E) :=
    continuous_exp.continuousAt.tendsto.comp hc
  have hInv : Tendsto (fun t => exp (w t 0*s t)) atTop (𝓝 E⁻¹) := by
    simpa only [exp_neg,inv_inv] using hEt.inv₀ hE.ne'
  have hprodZ : Tendsto (fun t => ∏ i : Fin (r+1), (1-Z t*Q t i)⁻¹) atTop (𝓝 B) := by
    apply tendsto_finsetProd
    intro i _
    simpa only [one_mul] using (((hZ.mul (hP i)).const_sub 1).inv₀
      (by simpa using (sub_pos.mpr (hP' i)).ne'))
  have hprodX : Tendsto (fun t => colorProduct (w t)) atTop (𝓝 B) := by
    unfold colorProduct
    simp only [colorRatio_eq]
    apply tendsto_finsetProd
    intro i _
    simpa only [div_one,Pi.div_apply] using ((((hP i).div hX one_ne_zero).const_sub 1).inv₀
      (by simpa using (sub_pos.mpr (hP' i)).ne'))
  have hdbl : Tendsto (fun t => (1-(Z t*Q t 0)^2)⁻¹) atTop (𝓝 ((1-P 0^2)⁻¹)) := by
    simpa only [one_mul] using ((((hZ.mul (hP 0)).pow 2).const_sub 1).inv₀
      (by simpa using (sub_pos.mpr (pow_lt_one₀ (hP₀ 0) (hP' 0) (by decide : 2 ≠ 0))).ne'))
  have hL := tendsto_mediumColorLog_varying hσ hσ' P hP₀ hP₁ Q Z
    (fun t => (q t).a) hP hZ ha hQρ hZm
  have hbnd : B*(1-P 0^2)⁻¹ ≤ E := by
    apply le_of_tendsto_of_tendsto (hprodZ.mul hdbl) (continuous_exp.continuousAt.tendsto.comp hL)
    filter_upwards [hQρ,hZm] with t hq hz
    exact mediumColorLog_exp_gap (Q t) (exp_pos _) hz.2 hρ' (fun _ => exp_pos _)
      (fun i => (hq.2 i).trans_eq hσq) 0 (q t).a_ge_two
  have hmargin : m^2 ≤ 1-E⁻¹*B := by
    have hd : 0 < 1-P 0^2 := sub_pos.mpr (pow_lt_one₀ (hP₀ 0) (hP' 0) (by decide))
    have h' := (div_le_iff₀ hd).mp (show B/(1-P 0^2) ≤ E by simpa [div_eq_mul_inv] using hbnd)
    have he : E⁻¹*B ≤ 1-P 0^2 := by
      rw [← div_eq_inv_mul,div_le_iff₀ hE,mul_comm]
      exact h'
    have hm' := pow_le_pow_left₀ hm.le hPm 2
    linarith only [hm',he]
  have hcut' : Tendsto (fun t => X t^((q t).a+1)) atTop (𝓝 0) := by
    simpa only [pow_succ,zero_mul] using hcut.mul hX
  have hden : Tendsto (fun t => 1-Z t*X t^((q t).a+1)) atTop (𝓝 1) := by
    simpa only [mul_zero,sub_zero] using (hZ.mul hcut').const_sub 1
  have hshell : Tendsto (fun t => 1+Z t*(colorProduct (w t)-1)/(1-Z t*X t^((q t).a+1)))
      atTop (𝓝 B) := by
    simpa only [one_mul,div_one,add_sub_cancel,Pi.div_apply] using
      ((hZ.mul (hprodX.sub_const 1)).div hden one_ne_zero).const_add 1
  have hfinal := ((hInv.mul hshell).const_sub 1).eventually_const_lt
    (show m^2/2 < 1-E⁻¹*B by linarith only [hmargin,sq_pos_of_pos hm])
  filter_upwards [hfinal,hpoint,hcolor] with t ht hp hq
  exact insertion_ge_margin (q t).a_le_b (hp.neg 0) (color_lt_head_of_ratio_le hρ' hq.2)
    hp.tilt hp.low hp.high ht.le

/-- Bounded positive-color widths give a strict gap even when some
limiting color radii vanish. The first color alone supplies the margin. -/
theorem eventually_medium_insertion_lower (q : CaseSequence r)
    (w : ℕ → Fin (r+2) → ℝ) (θ s ξ : ℕ → ℝ)
    {m ρ : ℝ} (hm : 0 < m) (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    (ha : Tendsto (fun t => (q t).a) atTop atTop)
    (hX : Tendsto (fun t => exp (w t 0)) atTop (𝓝 1))
    (hZ : Tendsto (fun t => exp (ξ t)) atTop (𝓝 1))
    (hcut : Tendsto (fun t => exp (w t 0)^(q t).a) atTop (𝓝 0))
    (hpoint : ∀ᶠ t in atTop, CountPoint (q t) (w t) (θ t) (s t) (ξ t))
    (hcolor : ∀ᶠ t in atTop, m ≤ exp (w t 1) ∧
      ∀ i : Fin (r+1), exp (w t i.succ) ≤ ρ*exp (w t 0)) :
    ∀ᶠ t in atTop, (m^2/2)*scale (w t 0) (q t).a (q t).b (s t) ≤
      insertion (q t).a (q t).b (w t) (s t) (ξ t) := by
  apply eventually_of_subseq
  intro φ hφ
  let Q (t : ℕ) (i : Fin (r+1)) := exp (w (φ t) i.succ)
  have he : ∀ᶠ t in atTop, Q t ∈ Set.Icc (fun _ => (0:ℝ)) (fun _ => ρ) := by
    filter_upwards [hφ.tendsto_atTop.eventually hpoint,hφ.tendsto_atTop.eventually hcolor]
      with t hp hc
    exact ⟨fun _ => (exp_pos _).le,fun i => (hc.2 i).trans
      (mul_le_of_le_one_right hρ (exp_le_one_iff.mpr (hp.neg 0).le))⟩
  obtain ⟨P,_,ψ,hψ,hP⟩ := isCompact_Icc.tendsto_subseq' he.frequently
  let f := φ ∘ ψ
  have hf := (hφ.comp hψ).tendsto_atTop
  refine ⟨ψ,hψ,eventually_medium_lower_of_limit (q ∘ f) (w ∘ f) (θ ∘ f) (s ∘ f) (ξ ∘ f)
    hm hρ hρ' (ha.comp hf) (hX.comp hf) (hZ.comp hf) (hcut.comp hf) (hf.eventually hpoint)
    (hf.eventually hcolor) P (tendsto_pi_nhds.mp hP)⟩

end
end Foulkes.FixedScale.Transition.EmptySign
