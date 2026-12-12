import Foulkes.Transition.ActiveGapReal.Bounded
import Foulkes.Transition.ActiveGapReal.BoundedColor
import Foulkes.Transition.ActiveGapReal.BoundedDecay
import Foulkes.Transition.ActiveReal.Classification

namespace Foulkes.FixedScale.Transition.ActiveGapReal

open Real Finset Filter Topology Spatial
open ActiveReal (Centered Reference)
noncomputable section

variable {r : ℕ}

structure BoundedPointControl (q : Configuration r) (ref : Reference q)
    (κ : ℝ) (n : ℕ) (x : Sample r) : Prop where
  proxy : x.d = q.a → exp ((n:ℝ)*x.z.v 0)*colorFactor x.z.v ≤ (1-exp x.u)*exp (-3*κ/4)
  colors : ∀ i : Fin (r+1), x.z.v i.succ < x.z.v 0
  head_close : ((q.b:ℝ)+1)*|x.z.v 0-ref.v 0| ≤ κ/32
  color_close : |log (colorFactor x.z.v)-log (colorFactor ref.v)| ≤ κ/32
  near_width : (-x.z.v 0)*((q.a:ℝ)^(1/16:ℝ)) ≤ κ/16
  shell_gap : ∀ j ≥ q.a, exp (-κ/8) ≤ 1-largestShellWeight j x.u x.z.v

private def centeredSaddle {q : Configuration r} {n d : ℕ} {x : Sample r} (h : Centered q n d x) :
    Saddle x.d (ActiveReal.loads q) x.u :=
  ⟨x.z.v,x.z.count,x.z.neg,x.z.strict,x.z.fits,fun i => (x.z.eqs i).trans (congrFun h.loads i)⟩

private theorem horizon_decay {H : ℕ → ℝ} (hH : Tendsto H atTop atTop) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun n => exp (-H n/C)) atTop (𝓝 0) := by
  refine (tendsto_exp_neg_atTop_nhds_zero.comp (hH.atTop_div_const hC)).congr ?_
  intro t
  change exp (-(H t/C)) = exp (-H t/C)
  congr 1
  ring

private theorem mul_horizon_decay {H : ℕ → ℝ} (hH : Tendsto H atTop atTop)
    {C : ℝ} (hC : 0 < C) (D : ℝ) :
    Tendsto (fun n => (H n+D)*exp (-H n/C)) atTop (𝓝 0) := by
  have ht := horizon_decay hH hC
  have hm := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/C)
    (div_pos zero_lt_one hC)).comp hH
  have he : Tendsto (fun n => H n*exp (-H n/C)) atTop (𝓝 0) := by
    refine hm.congr ?_
    intro t
    change (H t)^(1:ℝ)*exp (-(1/C)*H t) = _
    rw [rpow_one]
    congr 2
    ring
  simpa only [add_mul,mul_zero,zero_add] using he.add (ht.const_mul D)

set_option maxHeartbeats 1200000 in
theorem eventually_bounded_control (s : CaseSequence r)
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (hn : ∀ t, (s t).Normal)
    (hm : Tendsto (fun t => (s t).m/((s t).a:ℝ)^2) atTop (𝓝 0))
    (hlog : UpperBound (fun t => (s t).hScale) (fun t => log ((s t).a:ℝ)))
    (hk : UpperBound (fun t => (s t).scale) (fun t => (s t).k))
    {B₀ : ℝ} (hB₀ : 0 < B₀) (hB : ∀ᶠ t in atTop, colorScale (s t) ≤ B₀)
    {M : ℝ} (hM : 0 ≤ M)
    (hpole : ∀ᶠ t in atTop, ∀ n d x, Centered (s t) n d x →
      n ≤ (s t).b → (s t).a ≤ d → ((s t).a:ℝ)^(-(1/64:ℝ)) ≤ 1-exp x.u) :
    ∃ κ > (0:ℝ), ∀ᶠ t in atTop,
      ∃ ref : Reference (s t), ∀ n d x, Centered (s t) n d x →
        (s t).a ≤ n → n ≤ (s t).b → (s t).a ≤ d →
        -M ≤ x.u → BoundedPointControl (s t) ref κ n x := by
  obtain ⟨K,hK,hk⟩ := hk
  obtain ⟨C,hC,hgeo⟩ := ActiveReal.saddle_geometry r M hK
  let W := C*B₀
  let D := C^2*W*B₀
  let p := 1/C
  let κ := p^2/4
  have hW : 0 < W := mul_pos hC hB₀
  have hp : 0 < p := div_pos zero_lt_one hC
  have hκ : 0 < κ := by unfold κ; positivity
  obtain ⟨L,hL,hdist⟩ := bounded_reference_comparison_constants r M C W hM hC hW
  obtain ⟨J,hJ,hEnergy⟩ := bounded_energy_decay_constants r M C D hM hC
  let A (t : ℕ) := (s t).aScale
  let H (t : ℕ) := (s t).hScale
  let α (t : ℕ) : ℝ := (s t).a
  let e (t : ℕ) := exp (-H t/C)
  let f (t : ℕ) := exp (-H t/(2*C))
  let g (t : ℕ) := exp (-H t/(4*C))
  let T (t : ℕ) := C*α t^(-(3/4:ℝ))
  let U (t : ℕ) := 2*exp D*e t
  let S (t : ℕ) := (r+1:ℝ)*W*(U t+3*T t)+2*(r+2:ℝ)*f t
  let B₁ := (r+1:ℝ)*B₀^2+1
  have hH : Tendsto H atTop atTop := hScale_tendsto_atTop s hn hm
  have hα : Tendsto α atTop atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  have he : Tendsto e atTop (𝓝 0) := horizon_decay hH hC
  have hf : Tendsto f atTop (𝓝 0) := horizon_decay hH (mul_pos (by norm_num) hC)
  have hg : Tendsto g atTop (𝓝 0) := horizon_decay hH (mul_pos (by norm_num) hC)
  have hT : Tendsto T atTop (𝓝 0) := by
    simpa only [T,mul_zero,Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/4)).comp hα).const_mul C
  have hU : Tendsto U atTop (𝓝 0) := by simpa only [U,mul_zero] using he.const_mul (2*exp D)
  have hS : Tendsto S atTop (𝓝 0) := by
    simpa only [S,mul_zero,add_zero] using
      ((hU.add (hT.const_mul 3)).const_mul ((r+1:ℝ)*W)).add (hf.const_mul (2*(r+2:ℝ)))
  have hTailGrowth : Tendsto (fun t => L*√J*(H t+B₁)*g t) atTop (𝓝 0) := by
    simpa only [g,mul_zero,mul_assoc] using
      (mul_horizon_decay hH (mul_pos (by norm_num : (0:ℝ) < 4) hC) B₁).const_mul (L*√J)
  have hColorGrowth : Tendsto (fun t => L*√J*g t) atTop (𝓝 0) := by
    simpa only [mul_zero] using hg.const_mul (L*√J)
  have hNearGrowth : Tendsto (fun t => C*α t^(-(11/16:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 11/16)).comp hα).const_mul C
  have hRelGrowth : Tendsto (fun t => 2*C*α t^(-(47/64:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 47/64)).comp hα).const_mul (2*C)
  have hhalf := he.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)
  have hden := he.eventually_lt_const (sub_pos.mpr (exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos hκ) (by norm_num : (0:ℝ) < 8))))
  have hδt := he.const_mul (exp D)
  rw [mul_zero] at hδt
  have hsmallδ := hδt.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)
  have hτt := hT.const_mul 2
  rw [mul_zero] at hτt
  have hsmallτ := hτt.eventually_lt_const (inv_pos.mpr hW)
  have hlarge : Tendsto (fun t => ActiveReal.loads (s t) 0) atTop atTop :=
    tendsto_atTop_mono (fun t => by rw [ActiveReal.loads_head]; linarith only [(hn t).1,Nat.cast_nonneg (α:=ℝ) r]) hα
  have haPow := eventually_pow_le_aScale s ha hn hlog (by norm_num : (0:ℝ) < 1/4)
  refine ⟨κ,hκ,?_⟩
  filter_upwards [hk,hB,hpole,ActiveReal.eventually_reference ha hn hm,haPow,
    hlarge.eventually_gt_atTop (2^(r+3)),hhalf,hden,hsmallδ,hsmallτ,
    hf.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    hS.eventually_lt_const hκ,hTailGrowth.eventually_lt_const (div_pos hκ (by norm_num : (0:ℝ) < 32)),
    hColorGrowth.eventually_lt_const (div_pos hκ (by norm_num : (0:ℝ) < 32)),
    hNearGrowth.eventually_lt_const (div_pos hκ (by norm_num : (0:ℝ) < 16)),
    hRelGrowth.eventually_lt_const (sub_pos.mpr (one_lt_exp_iff.mpr (div_pos hκ (by norm_num : (0:ℝ) < 8))))] with
    t hkt hBt hpt hrt hAt hwt eht edt hsd hst hft hSt hHt hLt hNt hRt
  let q := s t
  obtain ⟨ref⟩ := hrt
  refine ⟨ref,?_⟩
  intro n d x hx hna hnb hda hmu
  let z := centeredSaddle hx
  let τ := -x.z.v 0
  let δ := 1-exp x.u
  have hzt := hgeo q z (hn t) hkt hwt hmu
  have hrf := hgeo q ref (hn t) hkt hwt (neg_nonpos.mpr hM)
  obtain ⟨hVz,hVhi,hAz,hAhi,hcz,h1z⟩ := hzt
  obtain ⟨hVr,_,hAr,hAri,hcr,_⟩ := hrf
  have hα : 0 < α t := q.a_pos
  have hA₁ : 1 ≤ A t := by
    have hh : (α t)^(3/4:ℝ) ≤ A t := by
      simpa only [show 1-(1/4:ℝ)=3/4 by norm_num] using hAt.1
    exact (one_le_rpow (show 1 ≤ α t by
      change (1:ℝ) ≤ q.a
      exact_mod_cast ((by decide : 1 ≤ 2).trans q.a_ge_two))
      (by norm_num)).trans hh
  have hApos := zero_lt_one.trans_le hA₁
  have hτ : τ ≤ T t := by
    have hh := (head_inverse_bounds x.z.neg hApos hC hAz hAhi).2
    have hA' : (α t)^(3/4:ℝ) ≤ A t := by
      simpa only [show 1-(1/4:ℝ)=3/4 by norm_num] using hAt.1
    refine hh.trans ?_
    unfold T
    rw [rpow_neg hα.le,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (rpow_pos_of_pos hα _) hA') hC.le
  have hwZ (i : Fin (r+1)) : width z.v i.succ ≤ W :=
    (hcz _ (Fin.succ_ne_zero i)).trans (mul_le_mul_of_nonneg_left hBt hC.le)
  have hwR (i : Fin (r+1)) : width ref.v i.succ ≤ W :=
    (hcr _ (Fin.succ_ne_zero i)).trans (mul_le_mul_of_nonneg_left hBt hC.le)
  have hcZ (i : Fin (r+1)) : z.v i.succ ≤ 2*z.v 0 := by
    have hh := (width_lower z.neg i.succ).trans
      (mul_le_mul_of_nonneg_left (hwZ i) (neg_nonneg.mpr (z.neg i.succ).le))
    have he : 2*τ ≤ W⁻¹ := (mul_le_mul_of_nonneg_left hτ (by norm_num)).trans hst.le
    have hi : W⁻¹ ≤ -z.v i.succ := by rw [← one_div]; exact (div_le_iff₀ hW).mpr hh
    change 2*(-z.v 0) ≤ W⁻¹ at he
    linarith only [he,hi]
  have hcR (i : Fin (r+1)) : ref.v i.succ ≤ 2*ref.v 0 := by
    have hh := (width_lower ref.neg i.succ).trans
      (mul_le_mul_of_nonneg_left (hwR i) (neg_nonneg.mpr (ref.neg i.succ).le))
    have hτR := (head_inverse_bounds ref.neg hApos hC hAr hAri).2
    have hA' : (α t)^(3/4:ℝ) ≤ A t := by
      simpa only [show 1-(1/4:ℝ)=3/4 by norm_num] using hAt.1
    have hτR' : -ref.v 0 ≤ T t := hτR.trans (by
      unfold T
      rw [rpow_neg hα.le,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (rpow_pos_of_pos hα _) hA') hC.le)
    have he : 2*(-ref.v 0) ≤ W⁻¹ := (mul_le_mul_of_nonneg_left hτR' (by norm_num)).trans hst.le
    have hi : W⁻¹ ≤ -ref.v i.succ := by rw [← one_div]; exact (div_le_iff₀ hW).mpr hh
    linarith only [he,hi]
  have hδ : δ ≤ exp D*e t := by
    have h := bounded_countPole_upper hx hna (q.a_ge_two.trans hda) hC hApos hAz hAhi hVhi hwZ
    rw [← exp_add]
    exact h.trans (exp_le_exp.mpr (by
      unfold D H
      have hh := mul_le_mul_of_nonneg_left hBt (by positivity : 0 ≤ C^2*W)
      rw [neg_div,← sub_eq_add_neg]
      exact sub_le_sub_right hh _))
  have hδhalf : δ ≤ 1/2 := hδ.trans hsd.le
  have hTilt : -x.u ≤ U t := (tilt_le_two_pole x.z.count hδhalf).trans
    ((mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold U; ring))
  have hJbound := hEnergy ref z (hx.degree.symm ▸ hda) hwt hmu hApos hAri eht.le hδ hδhalf
  have hroot : √(energy (parts (r+2) x.d 2) x.u x.z.v x.u ref.v/q.scale) ≤ √J*g t := by
    have hh := sqrt_le_sqrt hJbound
    rw [sqrt_mul hJ.le,sqrt_real_exp] at hh
    exact hh.trans_eq (by unfold g H; congr 2; ring)
  have hlim := hdist ref z hwt hmu hA₁ hVz hVhi hVr hAz hAhi hAr hcZ hcR hwZ hwR
  have hrel : (q.b:ℝ)+1 ≤ (H t+B₁)*A t := by
    have hh := width_div_aScale_le (hn t)
    have hBpow := pow_le_pow_left₀ (zero_le_one.trans (one_le_colorScale (hn t))) hBt 2
    have h := mul_le_mul_of_nonneg_left hBpow (show 0 ≤ (r+1:ℝ) by positivity)
    have hbb := (div_le_iff₀ hApos).mp (hh.trans (add_le_add le_rfl h))
    have hAA : (1:ℝ) ≤ A t := hA₁
    change (q.b:ℝ) ≤ (H t+(r+1:ℝ)*B₀^2)*A t at hbb
    unfold B₁
    nlinarith only [hbb,hAA]
  have hroot' : L*√(energy (parts (r+2) x.d 2) x.u x.z.v x.u ref.v/q.scale) ≤ L*√J*g t :=
    (mul_le_mul_of_nonneg_left hroot hL.le).trans_eq (by ring)
  have hHead : ((q.b:ℝ)+1)*|x.z.v 0-ref.v 0| ≤ κ/32 := by
    have hh := mul_le_mul_of_nonneg_right hrel (abs_nonneg (x.z.v 0-ref.v 0))
    have he := mul_le_mul_of_nonneg_left (hlim.1.trans hroot') (show 0 ≤ H t+B₁ by
      have hp : 0 ≤ H t := div_nonneg hα.le hApos.le
      unfold B₁; positivity)
    calc
      _ ≤ (H t+B₁)*(A t*|x.z.v 0-ref.v 0|) := hh.trans_eq (by ring)
      _ ≤ (H t+B₁)*(L*√J*g t) := he
      _ = L*√J*(H t+B₁)*g t := by ring
      _ ≤ _ := hHt.le
  have hColor : |log (colorFactor x.z.v)-log (colorFactor ref.v)| ≤ κ/32 :=
    hlim.2.trans (hroot'.trans hLt.le)
  have hTail : exp (((d-1:ℕ):ℝ)*x.z.v 0) ≤ f t := by
    have hed : (α t)/2 ≤ (d-1:ℕ) := by
      have ha2 : (2:ℝ) ≤ α t := by unfold α; exact_mod_cast q.a_ge_two
      rw [Nat.cast_sub (((by decide : 1 ≤ 2).trans q.a_ge_two).trans hda),Nat.cast_one]
      have hd' : α t ≤ d := Nat.cast_le.mpr hda
      linarith only [ha2,hd']
    have hh := mul_le_mul_of_nonpos_right hed (x.z.neg 0).le
    have he := log_le_log (exp_pos _) (head_tail_scale hApos hC x.z.neg hAhi)
    rw [log_exp,log_exp] at he
    apply exp_le_exp.mpr
    calc
      _ ≤ ((q.a:ℝ)*x.z.v 0)/2 := hh.trans_eq (by unfold α; ring)
      _ ≤ (-(q.hScale)/C)/2 := div_le_div_of_nonneg_right he (by norm_num)
      _ = _ := by unfold H; ring
  have hcount : (1:ℝ)/2 ≤ exp x.u := by unfold δ at hδhalf; linarith only [hδhalf]
  have herr : κ+(r+1:ℝ)*W*(-x.u-3*x.z.v 0)+2*(r+2:ℝ)*exp (((d-1:ℕ):ℝ)*x.z.v 0) ≤ p^2/2 := by
    have hh := mul_le_mul_of_nonneg_left
      (add_le_add hTilt (mul_le_mul_of_nonneg_left hτ (by norm_num : (0:ℝ) ≤ 3)))
      (show 0 ≤ (r+1:ℝ)*W by positivity)
    have he := mul_le_mul_of_nonneg_left hTail (show 0 ≤ 2*(r+2:ℝ) by positivity)
    unfold S at hSt
    unfold τ at hh
    unfold κ at hSt ⊢
    linarith only [hh,he,hSt]
  have hpole' : δ+2*τ ≤ δ*exp (κ/8) := by
    have hp : α t^(-(1/64:ℝ)) ≤ δ := hpt n d x hx hnb hda
    have hlt : 2*τ ≤ (exp (κ/8)-1)*δ := by
      have hh := mul_le_mul_of_nonneg_left hτ (by norm_num : (0:ℝ) ≤ 2)
      unfold T at hh
      have he : 2*(C*α t^(-(3/4:ℝ))) =
          (2*C*α t^(-(47/64:ℝ)))*α t^(-(1/64:ℝ)) := by
        rw [mul_assoc (2*C),← rpow_add hα]
        norm_num
        ring
      rw [he] at hh
      exact hh.trans (mul_le_mul hRt.le hp (rpow_nonneg hα.le _)
        (sub_nonneg.mpr (one_le_exp_iff.mpr (div_nonneg hκ.le (by norm_num)))))
    linarith only [hlt]
  have hShell (j : ℕ) (hj : q.a ≤ j) : exp (-κ/8) ≤ 1-largestShellWeight j x.u x.z.v := by
    have hs := (largestShellWeight_le_head hApos hC x.z.count x.z.neg hAhi hj).trans edt.le
    linarith only [hs]
  have hColor' (i : Fin (r+1)) : x.z.v i.succ < x.z.v 0 := by
    have hh := hcZ i
    change x.z.v i.succ ≤ 2*x.z.v 0 at hh
    linarith only [hh,x.z.neg 0]
  have hsurplus₀ := bounded_color_surplus x.z.count x.z.neg hcZ hwZ hp.le h1z hcount (hTail.trans hft.le) herr
  refine ⟨?_,hColor',hHead,hColor,?_,hShell⟩
  · intro hdx
    have hdq := hx.degree.symm.trans hdx
    have hx' : Centered q n q.a x := hdq ▸ hx
    have hsurplus : log (colorFactor x.z.v)+κ ≤ τ*ActiveReal.positiveMean q.a x.u x.z.v := by
      simpa only [hdq] using hsurplus₀
    exact bounded_target_proxy hx' hColor' (hShell _ le_rfl) hpole' hsurplus
  · have hh := mul_le_mul_of_nonneg_right hτ (rpow_nonneg hα.le (1/16:ℝ))
    unfold T at hh
    rw [mul_assoc,← rpow_add hα,show -(3/4:ℝ)+1/16 = -(11/16:ℝ) by norm_num] at hh
    exact hh.trans hNt.le

end
end Foulkes.FixedScale.Transition.ActiveGapReal
