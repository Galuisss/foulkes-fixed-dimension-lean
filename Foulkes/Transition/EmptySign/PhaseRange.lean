import Foulkes.Transition.EmptySign.PhaseReference

namespace Foulkes.FixedScale.Transition.EmptySign

open Finset Real Filter Topology Spatial ActiveShell EmptyCenter
open LargeBox (Phases)
noncomputable section

variable {r : ℕ}

private theorem eventually_horizon_pow (q : CaseSequence r)
    (ha : Tendsto (fun t => ((q t).a:ℝ)) atTop atTop)
    {γ : ℝ} (hγ : 0 < γ) :
    ∀ K > (0:ℝ), UpperBound (fun t => (q t).hScale) (fun t => log (q t).a) →
      ∀ᶠ t in atTop, K*(q t).hScale ≤ ((q t).a:ℝ)^γ := by
  intro K hK hH
  obtain ⟨J,hJ,hH⟩ := hH
  have h := ((isLittleO_log_rpow_atTop hγ).comp_tendsto ha).bound
    (show 0 < 1/(K*J) by positivity)
  filter_upwards [hH,h] with t hH h
  change ‖log ((q t).a:ℝ)‖ ≤ 1/(K*J)*‖((q t).a:ℝ)^γ‖ at h
  rw [Real.norm_of_nonneg (q t).log_a_pos.le,
    Real.norm_of_nonneg (rpow_nonneg (q t).a_pos.le _)] at h
  exact ((mul_le_mul_of_nonneg_left hH hK.le).trans_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_left h (mul_nonneg hK.le hJ.le)).trans_eq (by field_simp))

private theorem eventually_volume_pow (q : CaseSequence r)
    (ref : ∀ t, ActiveReal.Reference (q t))
    (ha : Tendsto (fun t => (q t).a) atTop atTop)
    (hn : ∀ t, (q t).Normal) {C : ℝ} (hC : 0 < C)
    (hH : UpperBound (fun t => (q t).hScale) (fun t => log (q t).a))
    (hV : ∀ᶠ t in atTop, (q t).scale ≤ C*volume (ref t).v) :
    ∀ᶠ t in atTop, ((q t).a:ℝ)^(7/8:ℝ) ≤ volume (ref t).v := by
  have ha' := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  have hpow := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<7/64)).comp ha').eventually_ge_atTop C
  filter_upwards [hV,hpow,eventually_pow_le_aScale q ha hn hH (by norm_num : (0:ℝ)<1/64)]
    with t hV hC₀ hA
  have h := mul_le_mul_of_nonneg_right hC₀ (rpow_nonneg (q t).a_pos.le (7/8:ℝ))
  change C*((q t).a:ℝ)^(7/8:ℝ) ≤ ((q t).a:ℝ)^(7/64:ℝ)*((q t).a:ℝ)^(7/8:ℝ) at h
  rw [← rpow_add (q t).a_pos,show (7/64:ℝ)+7/8=1-1/64 by norm_num] at h
  exact le_of_mul_le_mul_left (h.trans (hA.2.trans hV)) hC

/-- In the central angles, moving the spatial logarithms by their
reference saddle phases changes the normalized mixed insertion by a
negative power of the width. The count and tilt may already be complex. -/
theorem eventually_insertion_phase_of_reference (q : CaseSequence r)
    (ref : ∀ t, ActiveReal.Reference (q t)) (ν : ℕ → Fin (r+2) → ℝ) (s₀ : ℕ → ℝ)
    {ε η κ C : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/64) (hη : 0 < η) (hκ : 0 ≤ κ) (hC : 0 < C)
    (ha : Tendsto (fun t => (q t).a) atTop atTop) (hn : ∀ t, (q t).Normal)
    (hscale : UpperBound (fun t => (q t).scale) (fun t => (q t).a))
    (hH : UpperBound (fun t => (q t).hScale) (fun t => log (q t).a))
    (hHlim : Tendsto (fun t => (q t).hScale) atTop atTop)
    (hreg : ∀ᶠ t in atTop, 2^(r+3) < ActiveReal.loads (q t) 0)
    (hgeo : ∀ᶠ t in atTop, Geometry (q t) (ref t).v C ∧ (q t).scale ≤ C*volume (ref t).v)
    (hclose : ∀ᶠ t in atTop, ∀ i, |ν t i-(ref t).v i| ≤ slack (ref t).v i/4)
    (hcount : ∀ᶠ t in atTop, 0 ≤ s₀ t ∧ s₀ t ≤ (1-η)*(q t).a) :
    ∃ D > (0:ℝ), ∀ᶠ t in atTop, ∀ V : Phases r, ‖V‖ ≤ ((q t).a:ℝ)^ε →
      ∀ p ∈ EmptyComplex.actualDisk (ref t).v (ν t) (((q t).a:ℝ)^(-ε)),
      ∀ s ξ : ℂ, ‖s-(s₀ t:ℂ)‖ ≤ κ*(q t).aScale → ξ.re ≤ 1 →
      ‖complexInsertion (q t).a (q t).b (move p (referenceAngle (ref t) V)) s ξ-
        complexInsertion (q t).a (q t).b p s ξ‖ ≤
        D*((q t).a:ℝ)^(-3/8:ℝ)*omega (q t) (ν t 0) (s₀ t) := by
  let a (t : ℕ) := ((q t).a:ℝ)
  have ha' : Tendsto a atTop atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  obtain ⟨HExp,hRate⟩ := scale_geometry q (fun t => (ref t).v) ha hn hscale hH hC
    (by norm_num : (0:ℝ)<8) (Eventually.of_forall fun t => (ref t).neg)
    (hgeo.mono fun _ ht => ht.1)
  obtain ⟨Q,hQ,hq⟩ := hscale
  have hB : ∀ᶠ t in atTop, colorScale (q t) ≤ (a t)^(1/64:ℝ) := by
    filter_upwards [hq,eventually_horizon_pow q ha' (by norm_num : (0:ℝ)<1/64) Q hQ hH]
      with t hq hH
    exact (colorScale_le_of_scale_le (hn t) hq).trans hH
  have hH₁ := eventually_horizon_pow q ha' (by norm_num : (0:ℝ)<1/64) 1 zero_lt_one hH
  have hH₂ := eventually_horizon_pow q ha' (half_pos hε) 1 zero_lt_one hH
  have hVol := eventually_volume_pow q ref ha hn hC hH (hgeo.mono fun _ ht => ht.2)
  let Z := √(Saddle.lowerConstant r 0)
  have hZ : 0 < Z := sqrt_pos.mpr (Saddle.lowerConstant_pos r 0)
  let K := 2*C+κ*(4*C+2*C*Z)
  have hK : 0 < K := by unfold K; positivity
  let E := 4*C*exp (2*K)
  let F := exp 1*((2:ℝ)^(2*(r+2))*C^2)
  let G := (2*C*(((r:ℝ)+1)+2+κ)+4*(2+exp 1)^2*((r:ℝ)+1))*Z
  have hG : 0 < G := by unfold G; positivity
  have hSmall : ∀ᶠ t in atTop, exp 1 * (exp (2*K)*exp (-(η*((q t).hScale/(2*C))))) ≤ 1/2 := by
    have h := (hHlim.atTop_div_const (show 0 < 2*C by positivity)).const_mul_atTop hη
    have ht := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)
    have h₀ := (ht.const_mul (exp (2*K))).const_mul (exp 1)
    simp only [mul_zero] at h₀
    exact h₀.eventually_le_const (by norm_num)
  refine ⟨(8+4*F)*E*G,by unfold F E; positivity,?_⟩
  filter_upwards [ha'.eventually_ge_atTop 1,hRate,hreg,hgeo,hclose,hcount,hB,hH₁,hH₂,hVol,hSmall,
    HExp.eventually_const_lt (by norm_num : (3:ℝ)/4<1),
    ((tendsto_rpow_neg_atTop hε).comp ha').eventually_le_const (by norm_num : (0:ℝ)<1/8)]
    with t ha₁ hRate hreg hgeo hclose hcount hB hH₁ hH₂ hVol hSmall hYr hρ V hV p hp s ξ hs hξ
  let x := q t
  let z := ref t
  let φ := referenceAngle z V
  let v := fun i => (p i).re
  let A := x.aScale
  let R := κ*A
  let ρ := (a t)^(-ε)
  have hA : 0 < A := div_pos (x.normal_m_pos (hn t)) x.scale_pos
  have ha₀ : 0 < a t := zero_lt_one.trans_le ha₁
  have hR : 0 ≤ R := mul_nonneg hκ hA.le
  have hxs := x.scale_pos
  change ρ ≤ 1/8 at hρ
  have hpd (i : Fin (r+2)) : ‖p i-(ν t i:ℂ)‖ ≤ ρ*slack z.v i := (hp i).le
  have hw₀ (i : Fin (r+2)) : ‖p i-(z.v i:ℂ)‖ ≤ slack z.v i/2 := by
    have hl := (norm_sub_le_norm_sub_add_norm_sub (p i) (ν t i:ℂ) (z.v i:ℂ))
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hl
    exact (hl.trans (add_le_add (hpd i) (hclose i))).trans (by
      have he := mul_le_mul_of_nonneg_right hρ (slack_pos z.neg i).le
      linarith only [he,slack_pos z.neg i])
  have hnear (i : Fin (r+2)) : |v i-z.v i| ≤ slack z.v i/2 := by
    have hh := Complex.abs_re_le_norm (p i-(z.v i:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re] at hh
    exact hh.trans (hw₀ i)
  have hl (i : Fin (r+2)) : 2*z.v i ≤ v i ∧ v i ≤ z.v i/2 := by
    have hh := abs_le.mp (hnear i)
    exact ⟨by linarith only [hh.1,slack_le z.v i,z.neg i],
      by linarith only [hh.2,slack_le z.v i]⟩
  have hv (i : Fin (r+2)) : v i < 0 := (hl i).2.trans_lt (div_neg_of_neg_of_pos (z.neg i) (by norm_num))
  have hsep (i : Fin (r+1)) : v i.succ ≤ 2*v 0 := by
    linarith only [(hl i.succ).2,(hl 0).1,hRate.2.2 i]
  have hQlt (i : Fin (r+1)) : tailRatio v i < 1 := by
    unfold tailRatio
    apply (div_lt_one (exp_pos _)).mpr
    exact exp_lt_exp.mpr (by linarith only [hsep i,hv 0])
  have hcmp (i : Fin (r+2)) : width z.v i ≤ 2*width v i ∧ width v i ≤ 2*width z.v i :=
    width_comparable_of_close hv z.neg i
      (by
        refine (mul_le_mul_of_nonneg_right (hnear i) (z.width_pos i).le).trans_eq ?_
        change slack z.v i/2*(slack z.v i)⁻¹ = _
        field_simp [(slack_pos z.neg i).ne'])
  have hVr : 1/2 ≤ exp (v 0) := by
    have hh := exp_le_exp.mpr (hl 0).1
    rw [two_mul,exp_add] at hh
    nlinarith only [hh,hYr,sq_nonneg (exp (z.v 0)-3/4)]
  have hYr' : 1/2 ≤ exp (z.v 0) := by linarith only [hYr]
  have hExp (i : Fin (r+2)) : exp (v i) ≤ exp 1*exp (z.v i) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    have hh := (abs_le.mp (hnear i)).2
    unfold slack at hh
    linarith only [hh,exp_pos (z.v i)]
  have hCphase : 0 < 2+exp 1 := by positivity
  have hVol' : (a t)^(7/16:ℝ) ≤ √(volume z.v) := by
    refine le_trans ?_ (sqrt_le_sqrt hVol)
    rw [sqrt_eq_rpow,← rpow_mul ha₀.le]
    norm_num
  let U := Z/√(volume z.v)*‖V‖
  have hU : 0 ≤ U := by unfold U; positivity
  have hUs : U ≤ Z*(a t)^(-27/64:ℝ) := by
    have hV' := hV.trans (rpow_le_rpow_of_exponent_le ha₁ hε')
    unfold U
    rw [mul_comm (Z/√(volume z.v)),← mul_div_assoc,mul_comm ‖V‖,mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left
      (div_le_div₀ (rpow_nonneg ha₀.le _) hV' (rpow_pos_of_pos ha₀ _) hVol') hZ.le).trans_eq ?_
    rw [← rpow_sub ha₀]
    congr 1
    norm_num
  have hUs' : U ≤ Z := hUs.trans (mul_le_of_le_one_right hZ.le
    (rpow_le_one_of_one_le_of_nonpos ha₁ (by norm_num)))
  have hφ₀ : |φ 0| ≤ 2*U/width z.v 0 := by
    rw [le_div_iff₀ (z.width_pos _)]
    have hh := referenceAngle_weighted z hreg V 0
    have he := mul_le_mul_of_nonneg_right hYr'
      (mul_nonneg (z.width_pos 0).le (abs_nonneg (φ 0)))
    change exp (z.v 0)*width z.v 0*|φ 0| ≤ U at hh
    nlinarith only [hh,he]
  have hAref : A/C ≤ width z.v 0 := (div_le_iff₀ hC).mpr (by
      simpa only [mul_comm] using hgeo.1.head_lower)
  have hsHead : ‖p 0‖ ≤ 4*C/A := by
    have hh := norm_add_le (p 0-(z.v 0:ℂ)) (z.v 0:ℂ)
    rw [sub_add_cancel,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (z.neg 0)] at hh
    have h := (hw₀ 0).trans (div_le_div_of_nonneg_right (slack_le z.v 0) (by norm_num : (0:ℝ) ≤ 2))
    have hh' : -z.v 0 ≤ 2*C/A := hRate.2.1
    rw [div_eq_mul_inv] at hh' ⊢
    have hca : 0 ≤ C*A⁻¹ := mul_nonneg hC.le (inv_pos.mpr hA).le
    linarith only [hh,h,hh',hca]
  have hAφ : (‖p 0‖+|φ 0|)*R ≤ K := by
    have hφ : |φ 0| ≤ (2*C*Z)/A := calc
      _ ≤ (2*Z)/(A/C) := hφ₀.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hUs'
        (by norm_num)) (div_pos hA hC) hAref)
      _ = _ := by field_simp
    have h := mul_le_mul_of_nonneg_right (add_le_add hsHead hφ) hR
    refine h.trans ?_
    change (4*C/A+2*C*Z/A)*(κ*A) ≤ _
    refine le_trans (le_of_eq (by field_simp : (4*C/A+2*C*Z/A)*(κ*A) = κ*(4*C+2*C*Z))) ?_
    exact le_add_of_nonneg_left (by positivity)
  have hNearA : ‖p 0-(ν t 0:ℂ)‖*(a t+1) ≤ K := by
    have hsl : slack z.v 0 ≤ C/A := by
      rw [show slack z.v 0 = (width z.v 0)⁻¹ by simp [slack,width]]
      exact (inv_anti₀ (div_pos hA hC) hAref).trans_eq (by rw [inv_div])
    have h₁ : (q t).hScale ≤ (a t)^(ε/2) := by simpa only [one_mul] using hH₂
    have hρX : ρ*(q t).hScale ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_left h₁ (rpow_nonneg ha₀.le (-ε))
      change ρ*(q t).hScale ≤ 1
      refine hh.trans ?_
      rw [← rpow_add ha₀]
      exact rpow_le_one_of_one_le_of_nonpos ha₁ (by linarith)
    have h₀ : (a t+1) ≤ 2*a t := by linarith only [ha₁]
    calc
      _ ≤ (ρ*(C/A))*(2*a t) := mul_le_mul
        ((hpd 0).trans (mul_le_mul_of_nonneg_left hsl (rpow_nonneg ha₀.le (-ε))))
          h₀ (by dsimp [a]; positivity) (by positivity)
      _ = (2*C)*(ρ*(q t).hScale) := by unfold Configuration.hScale A x a; ring
      _ ≤ 2*C := mul_le_of_le_one_right (by positivity) hρX
      _ ≤ K := le_add_of_nonneg_right (by positivity)
  have hν : ν t 0 ≤ z.v 0/2 := by
    have hh := (abs_le.mp (hclose 0)).2
    linarith only [hh,slack_le z.v 0,z.neg 0]
  have hν' : ν t 0 < 0 := hν.trans_lt (div_neg_of_neg_of_pos (z.neg 0) (by norm_num))
  have hpν := EmptyComplex.axisPerturbation_le (hclose 0)
    (EmptyComplex.actualDisk_subset_closedDisk z.neg hρ hp)
  have hpv : 2*ν t 0 ≤ v 0 := by
    have hh := Complex.abs_re_le_norm (p 0-(ν t 0:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re] at hh
    linarith only [(abs_le.mp (hh.trans hpν)).1,hν']
  have hsc : (1-exp (v 0))⁻¹ ≤ (2*C)*A :=
    ((hcmp 0).2.trans (mul_le_mul_of_nonneg_left hgeo.1.head_upper (by norm_num))).trans_eq (by ring)
  have hs₀ : s₀ t ≤ a t := hcount.2.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith))
  have hWA := axisPhaseRadius_le hν' hcount.1 hs₀ hNearA hAφ
  have hWF : axisPhaseRadius (p 0) (φ 0) x.a (s₀ t) R ≤
      exp (2*K)*exp (-(η*((q t).hScale/(2*C)))) := by
    refine hWA.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (exp_pos _).le)
    have hηA : η*a t ≤ a t-s₀ t := by linarith only [hcount.2]
    have hrate : 1/(2*C*A) ≤ -ν t 0 := by
      have hh := mul_le_mul_of_nonneg_left hRate.1 (show 0 ≤ (1:ℝ)/2 by norm_num)
      rw [show 1/(2*C*A) = (1/2)*(1/(C*(q t).aScale)) by
        change 1/(2*C*A) = (1/2)*(1/(C*A))
        field_simp]
      exact hh.trans (by linarith only [hν])
    have hh := mul_le_mul hrate hηA (mul_nonneg hη.le ha₀.le) (neg_nonneg.mpr hν'.le)
    change (1/(2*C*(q t).aScale))*(η*((q t).a:ℝ)) ≤
      -ν t 0 * (((q t).a:ℝ)-s₀ t) at hh
    unfold Configuration.hScale
    linarith only [hh,show (1/(2*C*(q t).aScale))*(η*((q t).a:ℝ))=
      η*(((q t).a:ℝ)/(q t).aScale/(2*C)) by ring]
  have hSm : axisPhaseRadius (p 0) (φ 0) x.a (s₀ t) R ≤ 1/2 := by
    exact (le_mul_of_one_le_left (axisPhaseRadius_nonneg _ _ _ _ _) (one_le_exp_iff.mpr zero_le_one)).trans
      ((mul_le_mul_of_nonneg_left hWF (exp_pos _).le).trans hSmall)
  have hSm' : exp ξ.re*exp (p 0).re^(x.a+1) ≤ 1/2 := by
    have hh : exp (p 0).re^(x.a+1) ≤ axisPhaseRadius (p 0) (φ 0) x.a (s₀ t) R := by
      rw [← exp_nat_mul,axisPhaseRadius,exp_le_exp]
      push_cast
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg (hv 0).le hcount.1,
        mul_nonneg (add_nonneg (norm_nonneg (p 0)) (abs_nonneg (φ 0))) hR]
    exact (mul_le_mul (exp_le_exp.mpr hξ) (hh.trans hWF) (pow_nonneg (exp_pos _).le _) (exp_pos _).le).trans hSmall
  have hMass : exp ξ.re*tailVolume v ≤ F*(a t)^(1/64:ℝ) := by
    have hvB : tailVolume v ≤ (2:ℝ)^(r+1)*(volume v/width v 0) := by
      simpa only [tailVolume,tailRatio,ActiveGapReal.colorFactor,exp_sub] using
        ActiveGapReal.colorFactor_le_volume (hv 0) hsep
    have hV' : volume v ≤ (2:ℝ)^(r+2)*C*x.scale := by
      have h := prod_le_prod₀ (s:=univ) (fun i _ => zero_le_one.trans (width_ge hv i))
        (fun i _ => (hcmp i).2)
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at h
      exact (h.trans (mul_le_mul_of_nonneg_left hgeo.1.volume_upper (by positivity))).trans_eq (by ring)
    have hW' : A/(2*C) ≤ width v 0 := by
      apply (div_le_iff₀ (by positivity : 0 < 2*C)).mpr
      exact hgeo.1.head_lower.trans ((mul_le_mul_of_nonneg_left (hcmp 0).1 hC.le).trans_eq (by ring))
    have hvol := div_le_div₀ (by positivity : 0 ≤ (2:ℝ)^(r+2)*C*x.scale)
      hV' (div_pos hA (by positivity : 0 < 2*C)) hW'
    have hv0 : 0 ≤ tailVolume v := prod_nonneg (fun i _ => inv_nonneg.mpr (sub_pos.mpr (hQlt i)).le)
    calc
      _ ≤ exp 1*((2:ℝ)^(r+1)*(((2:ℝ)^(r+2)*C*x.scale)/(A/(2*C)))) :=
        mul_le_mul (exp_le_exp.mpr hξ) (hvB.trans (mul_le_mul_of_nonneg_left hvol (by positivity)))
          hv0 (exp_pos _).le
      _ = F*colorScale x := by
        unfold F colorScale A
        rw [show 2*(r+2) = (r+1)+(r+2)+1 by omega,pow_add,pow_add,pow_one]
        field_simp [hC.ne',hA.ne']
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (by unfold F; positivity)
  have hP : phaseWeight v φ x.b (s₀ t) R ≤ G*(a t)^(-25/64:ℝ) := by
    have ht := reference_phaseWeight_le z hreg V hcount.1 hR hCphase hv hsep hVr hYr'
      (fun i => (hExp i).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num : (0:ℝ)≤2))
        (exp_pos _).le))
      (fun i => (hcmp i).2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (exp_pos _).le)
        (z.width_pos i).le))
    have hH' : x.hScale ≤ (a t)^(1/64:ℝ) := by simpa only [one_mul] using hH₁
    have hHp := rpow_le_rpow_of_exponent_le ha₁ (by norm_num : (1/64:ℝ)≤2/64)
    have hBp := pow_le_pow_left₀ (zero_le_one.trans (one_le_colorScale (hn t))) hB 2
    rw [← rpow_natCast (a t^(1/64:ℝ)) 2,← rpow_mul ha₀.le,
      show (1/64:ℝ)*((2:ℕ):ℝ)=2/64 by norm_num] at hBp
    have h₁ : 1 ≤ (a t)^(2/64:ℝ) := one_le_rpow ha₁ (by norm_num)
    have hba : ((x.b:ℝ)+s₀ t+R)/A ≤ (((r:ℝ)+1)+2+κ)*(a t)^(2/64:ℝ) := by
      have hq := width_div_aScale_le (hn t)
      have hs' : (s₀ t)/A ≤ x.hScale := div_le_div_of_nonneg_right hs₀ hA.le
      rw [add_div,add_div,show R/A = κ by unfold R; exact mul_div_cancel_right₀ _ hA.ne']
      have hhead := hH'.trans hHp
      have hh := mul_le_mul_of_nonneg_left hBp (by positivity : 0 ≤ (r:ℝ)+1)
      nlinarith only [hq,hs',hhead,hh,mul_le_mul_of_nonneg_left h₁ hκ]
    have hnum : 0 ≤ (x.b:ℝ)+s₀ t+R := add_nonneg (add_nonneg (Nat.cast_nonneg _) hcount.1) hR
    have hBa := div_le_div_of_nonneg_left hnum (div_pos hA hC) hAref
    have hBa' : ((x.b:ℝ)+s₀ t+R)/(A/C) = C*(((x.b:ℝ)+s₀ t+R)/A) := by field_simp
    rw [hBa'] at hBa
    have hBcoef := mul_le_mul_of_nonneg_left (hBa.trans (mul_le_mul_of_nonneg_left hba hC.le))
      (by norm_num : (0:ℝ) ≤ 2)
    have hConst : 4*(2+exp 1)^2*((r:ℝ)+1) ≤ (4*(2+exp 1)^2*((r:ℝ)+1))*(a t)^(2/64:ℝ) :=
      le_mul_of_one_le_right (by positivity) h₁
    have htotal := add_le_add hBcoef hConst
    have hU₀ : 0 ≤ (2*C*(((r:ℝ)+1)+2+κ)+4*(2+exp 1)^2*((r:ℝ)+1))*(a t)^(2/64:ℝ) :=
      by positivity
    refine ht.trans (mul_le_mul ?_ hUs hU hU₀) |>.trans_eq ?_
    · simpa only [mul_div_assoc] using htotal.trans_eq (by ring)
    · unfold G
      rw [show (2*C*(((r:ℝ)+1)+2+κ)+4*(2+exp 1)^2*((r:ℝ)+1))*(a t)^(2/64:ℝ)*
        (Z*(a t)^(-27/64:ℝ)) =
        (2*C*(((r:ℝ)+1)+2+κ)+4*(2+exp 1)^2*((r:ℝ)+1))*Z*
          ((a t)^(2/64:ℝ)*(a t)^(-27/64:ℝ)) by ring,
        ← rpow_add ha₀]
      congr 1
      norm_num
  have hAxis : axisPhaseRadius (p 0) (φ 0) x.a (s₀ t) R*gapSum (p 0).re x.a x.b ≤
      E*omega x (ν t 0) (s₀ t) := by
    exact (axisPhaseRadius_mul_gap_le_omega x hν' hcount.1 hs₀ hNearA hAφ
      (hv 0) hpv hsc).trans_eq (by unfold E; ring)
  have hMain := complexInsertion_phase_le x p φ s ξ hcount.1 hR hs (hv 0) hQlt hSm hSm' hAxis hMass
  have hO : 0 ≤ omega x (ν t 0) (s₀ t) := by
    unfold omega
    exact mul_nonneg (mul_nonneg hA.le (exp_pos _).le)
      (sub_nonneg.mpr (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr hν'.le)))
  have hBcoef : 8+4*(F*(a t)^(1/64:ℝ)) ≤ (8+4*F)*(a t)^(1/64:ℝ) := by
    have h := mul_le_mul_of_nonneg_left (one_le_rpow ha₁ (by norm_num : (0:ℝ)≤1/64))
      (by norm_num : (0:ℝ)≤8)
    linarith only [h]
  have hE : 0 < E := by unfold E; positivity
  have hF : 0 < F := by unfold F; positivity
  refine hMain.trans ((mul_le_mul (mul_le_mul_of_nonneg_right hBcoef (mul_nonneg hE.le hO))
    hP (by
      unfold phaseWeight
      exact add_nonneg (mul_nonneg (abs_nonneg _) (add_nonneg (add_nonneg (Nat.cast_nonneg _) hcount.1) hR)) (sum_nonneg fun i _ =>
        mul_nonneg (div_nonneg (by unfold tailRatio; positivity) (sub_pos.mpr (hQlt i)).le)
          (abs_nonneg _)))
    (mul_nonneg (mul_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) hF.le))
      (rpow_nonneg ha₀.le _)) (mul_nonneg hE.le hO))).trans_eq ?_)
  rw [show (8+4*F)*(a t)^(1/64:ℝ)*(E*omega x (ν t 0) (s₀ t))*(G*(a t)^(-25/64:ℝ)) =
    (8+4*F)*E*G*((a t)^(1/64:ℝ)*(a t)^(-25/64:ℝ))*omega x (ν t 0) (s₀ t) by ring,
    ← rpow_add ha₀,show (1/64:ℝ)+(-25/64) = -3/8 by norm_num]

end
end Foulkes.FixedScale.Transition.EmptySign
