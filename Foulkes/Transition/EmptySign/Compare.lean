import Foulkes.Transition.EmptySign.Sequence

namespace Foulkes.FixedScale.Transition.EmptySign

open Finset Real Filter Topology Spatial
noncomputable section

variable {r : ℕ}

theorem scale_geometry (q : CaseSequence r) (w : ℕ → Fin (r+2) → ℝ)
    (ha : Tendsto (fun t => (q t).a) atTop atTop) (hn : ∀ t, (q t).Normal)
    (hscale : UpperBound (fun t => (q t).scale) (fun t => (q t).a))
    (hH : UpperBound (fun t => (q t).hScale) (fun t => log (q t).a))
    {C L : ℝ} (hC : 0 < C) (hL : 0 < L) (hneg : ∀ᶠ t in atTop, ∀ i, w t i < 0)
    (hgeo : ∀ᶠ t in atTop, Geometry (q t) (w t) C) :
    Tendsto (fun t => exp (w t 0)) atTop (𝓝 1) ∧
    ∀ᶠ t in atTop,
      1/(C*(q t).aScale) ≤ -w t 0 ∧ -w t 0 ≤ 2*C/(q t).aScale ∧
      ∀ i : Fin (r+1), w t i.succ ≤ L*w t 0 := by
  have ha' : Tendsto (fun t => ((q t).a:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  have hp := (eventually_pow_le_aScale q ha hn hH (by norm_num : (0:ℝ)<1/2)).mono
    (fun t ht => by simpa only [show (1-1/2:ℝ)=1/2 by norm_num] using ht.1)
  have hA : Tendsto (fun t => (q t).aScale) atTop atTop :=
    tendsto_atTop_mono' atTop hp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp ha')
  have hW : Tendsto (fun t => width (w t) 0) atTop atTop := by
    apply tendsto_atTop.mpr
    intro K
    filter_upwards [hgeo,hA.eventually_ge_atTop (C*K)] with t ht hA
    exact le_of_mul_le_mul_left (hA.trans ht.head_lower) hC
  have hX : Tendsto (fun t => exp (w t 0)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub hW.inv_tendsto_atTop
    rw [sub_zero] at hh
    change Tendsto (fun t => 1-(width (w t) 0)⁻¹) atTop (𝓝 1) at hh
    simpa only [width,inv_inv,sub_sub_cancel] using hh
  obtain ⟨J,hJ,hH'⟩ := hH
  obtain ⟨K,hK,hscale⟩ := hscale
  have hsmall : ∀ᶠ t in atTop, (2*L)*C^2*colorScale (q t) ≤ (q t).aScale := by
    let δ := 1/((2*L)*C^2*K*J)
    have hδ : 0 < δ := by unfold δ; positivity
    have hl := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp_tendsto ha').bound hδ
    filter_upwards [hp,hH',hscale,hl] with t hp hH hscale hl
    change ‖log ((q t).a:ℝ)‖ ≤ δ*‖((q t).a:ℝ)^(1/2:ℝ)‖ at hl
    rw [Real.norm_of_nonneg (q t).log_a_pos.le,
      Real.norm_of_nonneg (rpow_nonneg (q t).a_pos.le _)] at hl
    have hB := (colorScale_le_of_scale_le (hn t) hscale).trans (mul_le_mul_of_nonneg_left hH hK.le)
    calc
      _ ≤ ((2*L)*C^2*K*J)*log ((q t).a:ℝ) :=
        (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by ring)
      _ ≤ _ := ((mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (2*L)*C^2*K*J)).trans_eq
        (by unfold δ; field_simp [hC.ne',hK.ne',hJ.ne',hL.ne'])).trans hp
  refine ⟨hX,?_⟩
  filter_upwards [hgeo,hneg,hsmall,hA.eventually_ge_atTop (2*C)] with t hg hh hsmall hA
  have h := head_rate_bounds hC hA hh hg
  refine ⟨h.1,h.2,fun i => ?_⟩
  have hAC : 0 < (q t).aScale := div_pos ((q t).normal_m_pos (hn t)) (q t).scale_pos
  have hB : 0 < colorScale (q t) := div_pos (q t).scale_pos hAC
  have htail : 1/(C*colorScale (q t)) ≤ -w t i.succ := by
    rw [div_le_iff₀ (mul_pos hC hB)]
    exact (width_lower hh i.succ).trans (mul_le_mul_of_nonneg_left (hg.tail_upper i)
      (neg_nonneg.mpr (hh i.succ).le))
  have hsplit : (L*(2*C))/(q t).aScale ≤ 1/(C*colorScale (q t)) := by
    rw [div_le_div_iff₀ hAC (mul_pos hC hB),one_mul]
    exact (le_of_eq (by ring)).trans hsmall
  have h2 := mul_le_mul_of_nonneg_left h.2 hL.le
  rw [← mul_div_assoc] at h2
  linarith only [h2.trans (hsplit.trans htail)]

/-- In the empty-count range, the exact real insertion has the scale
of the width-sensitive saddle factor in the transition estimate. -/
theorem eventually_insertion_compare_omega (q : CaseSequence r) (w : ℕ → Fin (r+2) → ℝ)
    (θ s ξ : ℕ → ℝ) {C p η : ℝ} (hC : 0 < C) (hp : 0 < p) (hη : 0 < η)
    (ha : Tendsto (fun t => (q t).a) atTop atTop) (hn : ∀ t, (q t).Normal)
    (hscale : UpperBound (fun t => (q t).scale) (fun t => (q t).a))
    (hH : UpperBound (fun t => (q t).hScale) (fun t => log (q t).a))
    (hHlim : Tendsto (fun t => (q t).hScale) atTop atTop)
    (hZ : Tendsto (fun t => exp (ξ t)) atTop (𝓝 1))
    (hgap : ∀ᶠ t in atTop, (q t).a < (q t).b)
    (hpoint : ∀ᶠ t in atTop, CountPoint (q t) (w t) (θ t) (s t) (ξ t))
    (hgeo : ∀ᶠ t in atTop, Geometry (q t) (w t) C)
    (hcount : ∀ᶠ t in atTop, p*(q t).scale ≤ s t ∧ s t ≤ (1-η)*(q t).a) :
    ∃ L U P : ℝ, 0 < L ∧ 0 < U ∧ 0 < P ∧
      ∀ᶠ t in atTop, L*omega (q t) (w t 0) (s t) ≤ insertion (q t).a (q t).b (w t) (s t) (ξ t) ∧
        insertion (q t).a (q t).b (w t) (s t) (ξ t) ≤ U*omega (q t) (w t 0) (s t) ∧
        ((q t).a:ℝ)^(-P) ≤ omega (q t) (w t 0) (s t) := by
  obtain ⟨hX,hW⟩ := scale_geometry q w ha hn hscale hH hC (by norm_num : (0:ℝ) < 2)
    (hpoint.mono fun _ h => h.neg) hgeo
  have hsep : ∀ᶠ t in atTop, ∀ i : Fin (r+1), w t i.succ < w t 0 := by
    filter_upwards [hpoint,hW] with t ht hW i
    linarith only [hW.2.2 i,ht.neg 0]
  have hcut : Tendsto (fun t => exp (w t 0)^(q t).a) atTop (𝓝 0) := by
    have hu := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hHlim.atTop_div_const hC))
    refine squeeze_zero' (Eventually.of_forall fun t => pow_nonneg (exp_pos _).le _) ?_ hu
    filter_upwards [hW] with t hW
    rw [← exp_nat_mul]
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hW.1 (Nat.cast_nonneg ((q t).a))
    change ((q t).a:ℝ)*w t 0 ≤ -(((q t).a:ℝ)/(q t).aScale/C)
    linarith only [h,show (1/(C*(q t).aScale))*((q t).a:ℝ)=((q t).a:ℝ)/(q t).aScale/C by ring]
  have htail : ∀ᶠ t in atTop, exp (w t 0*(((q t).a:ℝ)-s t+1)) ≤ 1/2 := by
    have haH := (hHlim.atTop_div_const hC).const_mul_atTop hη
    have hU := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp haH)).eventually_le_const (by norm_num : (0:ℝ)<1/2)
    filter_upwards [hW,hcount,hU,hpoint] with t hW hc hU hr
    refine le_trans (exp_le_exp.mpr ?_) hU
    have hA : 0 < (q t).aScale := div_pos ((q t).normal_m_pos (hn t)) (q t).scale_pos
    have hh : η*((q t).a:ℝ) ≤ ((q t).a:ℝ)-s t+1 := by linarith only [hc.2]
    have h := mul_le_mul hW.1 hh (mul_nonneg hη.le (Nat.cast_nonneg _))
      (neg_nonneg.mpr (hr.neg 0).le)
    change w t 0*(((q t).a:ℝ)-s t+1) ≤ -(η*(((q t).a:ℝ)/(q t).aScale/C))
    linarith only [h,show (1/(C*(q t).aScale))*(η*((q t).a:ℝ))=
      η*(((q t).a:ℝ)/(q t).aScale/C) by ring]
  have hcolor : ∀ᶠ t in atTop, (p/C)*colorScale (q t) ≤ -(w t 0*s t) ∧
      colorProduct (w t) ≤ ((2:ℝ)^(r+1)*C^2)*colorScale (q t) := by
    filter_upwards [hpoint,hW,hcount,hgeo] with t hr ht hs hg
    have hA : 0 < (q t).aScale := div_pos ((q t).normal_m_pos (hn t)) (q t).scale_pos
    refine ⟨?_,colorProduct_le_scale hC hA hr.neg hg ht.2.2⟩
    have h := mul_le_mul ht.1 hs.1 (mul_nonneg hp.le (q t).scale_pos.le)
      (neg_nonneg.mpr (hr.neg 0).le)
    unfold colorScale
    refine (le_of_eq ?_).trans (h.trans_eq (by ring))
    ring
  have hlower := eventually_insertion_lower q w θ s ξ hC (div_pos hp hC)
    (by positivity : 0 ≤ (2:ℝ)^(r+1)*C^2) ha hn hX hZ hcut hpoint hgeo hsep hcolor
  obtain ⟨J,hJ,hHupper⟩ := hH
  let D := 4*C*J
  let m := min ((1/C)^2/2) (1/2)
  have hD : 0 < D := by unfold D; positivity
  have hm : 0 < m := lt_min (half_pos (sq_pos_of_pos (one_div_pos.mpr hC))) (by norm_num)
  have ha' : Tendsto (fun t => ((q t).a:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  refine ⟨m/(2*C),2*C,D+1,by positivity,by positivity,by positivity,?_⟩
  filter_upwards [hpoint,hsep,hlower,htail,hW,hHupper,hgap,hgeo,
    hX.eventually_const_lt (by norm_num : (1:ℝ)/2<1),ha'.eventually_ge_atTop C]
    with t hr hsep hlower htail hW hHupper hgap hg hx haC
  let a := ((q t).a:ℝ)
  have hA : 0 < (q t).aScale := div_pos ((q t).normal_m_pos (hn t)) (q t).scale_pos
  have ha2 : 1 ≤ a := by
    unfold a
    exact_mod_cast ((by decide : 1 ≤ 2).trans (q t).a_ge_two)
  have hw : (-w t 0)*(a+1) ≤ D*log a := calc
    _ ≤ (2*C/(q t).aScale)*(2*a) := mul_le_mul hW.2.1
      (by linarith only [ha2]) (by positivity : 0 ≤ a+1) (by positivity)
    _ = (4*C)*(q t).hScale := by unfold Configuration.hScale a; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hHupper (by positivity : 0 ≤ 4*C)).trans_eq
      (by unfold D a; ring)
  have hpow := scale_power_lower (Nat.zero_lt_of_lt (q t).a_ge_two) hgap (hr.neg 0) hr.low hw
  have hcomp := scale_compare_omega (q t) (s:=s t) (hr.neg 0) hC hg.head_lower hg.head_upper rfl hx.le
  have hupper := insertion_le_two_scale (q t).a_le_b (hr.neg 0) hsep hr.tilt hr.low hr.high htail
  refine ⟨?_,hupper.trans ((mul_le_mul_of_nonneg_left hcomp.2 (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)),?_⟩
  · exact ((mul_le_mul_of_nonneg_left hcomp.1 hm.le).trans hlower).trans'
      (le_of_eq (by ring))
  · have ha₀ : 0 < a := (q t).a_pos
    have hf : C*a^(-(D+1)) ≤ a^(-D) := by
      refine (mul_le_mul_of_nonneg_right haC (rpow_nonneg ha₀.le _)).trans_eq ?_
      change a*a^(-(D+1)) = a^(-D)
      calc
        _ = a^(1:ℝ)*a^(-(D+1)) := by rw [rpow_one]
        _ = _ := by rw [← rpow_add ha₀]; congr 1; ring
    exact le_of_mul_le_mul_left (hf.trans (hpow.trans hcomp.2)) hC

/-- The comparison at actual mixed centers, using the finite spatial
reference with all shifted row loads. -/
theorem eventually_reference_insertion_compare_omega (q : CaseSequence r)
    (ref : ∀ t, ActiveReal.Reference (q t)) (w : ℕ → Fin (r+2) → ℝ) (θ s ξ : ℕ → ℝ)
    {p η : ℝ} (hp : 0 < p) (hη : 0 < η)
    (ha : Tendsto (fun t => (q t).a) atTop atTop) (hn : ∀ t, (q t).Normal)
    (hm : Tendsto (fun t => (q t).m/((q t).a:ℝ)^2) atTop (𝓝 0))
    (hk : UpperBound (fun t => (q t).scale) (fun t => (q t).k))
    (hscale : UpperBound (fun t => (q t).scale) (fun t => (q t).a))
    (hH : UpperBound (fun t => (q t).hScale) (fun t => log (q t).a))
    (hξ : Tendsto ξ atTop (𝓝 0))
    (hgap : ∀ᶠ t in atTop, (q t).a < (q t).b)
    (hpoint : ∀ᶠ t in atTop, CountPoint (q t) (w t) (θ t) (s t) (ξ t))
    (hclose : ∀ᶠ t in atTop, ∀ i, |w t i-(ref t).v i| * width (ref t).v i ≤ 1/4)
    (hcount : ∀ᶠ t in atTop, p*(q t).scale ≤ s t ∧ s t ≤ (1-η)*(q t).a) :
    ∃ L U P : ℝ, 0 < L ∧ 0 < U ∧ 0 < P ∧
      ∀ᶠ t in atTop, L*omega (q t) (w t 0) (s t) ≤ insertion (q t).a (q t).b (w t) (s t) (ξ t) ∧
        insertion (q t).a (q t).b (w t) (s t) (ξ t) ≤ U*omega (q t) (w t 0) (s t) ∧
        ((q t).a:ℝ)^(-P) ≤ omega (q t) (w t 0) (s t) := by
  have hhead := (ActiveReal.eventually_regular ha hn hm 0).mono
    (fun t ht => (ht (q t).a le_rfl).lower)
  obtain ⟨C,hC,hgeo⟩ := eventually_geometry_of_reference q ref w hn hk hhead
    (hpoint.mono fun _ ht => ht.neg) hclose
  have hZ : Tendsto (fun t => exp (ξ t)) atTop (𝓝 1) := by
    change Tendsto (exp ∘ ξ) atTop (𝓝 1)
    rw [← exp_zero]
    exact continuous_exp.continuousAt.tendsto.comp hξ
  exact eventually_insertion_compare_omega q w θ s ξ hC hp hη ha hn hscale hH
    (hScale_tendsto_atTop q hn hm) hZ hgap hpoint hgeo hcount

end
end Foulkes.FixedScale.Transition.EmptySign
