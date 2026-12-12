import Foulkes.FixedScale.Diagonal.Hessian
import Foulkes.FixedScale.LargeBox.Limit

namespace Foulkes.FixedScale.Diagonal
open Real Filter Topology LargeBox
noncomputable section

variable {r : ℕ} {s : CaseSequence r} {C ε : ℝ}

theorem eventually_controls (hC : 1 < C) (hε : 0 < ε)
    (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hb : ∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a)
    (hm : ∀ᶠ t in atTop, ε*((s t).a:ℝ)*(s t).b ≤ (s t).m ∧ ε*(s t).a ≤ (s t).k)
    (hk : UpperBound (fun t => (s t).k) (fun t => (s t).a)) :
    ∃ A T Θ δ : ℝ, 0 < δ ∧ ∀ᶠ t in atTop,
      Controls (src (s t)) A T Θ δ ∧ Controls (tgt (s t)) A T Θ δ := by
  obtain ⟨D,_,hD⟩ := hk
  let T := Color.countBound r C D
  let Θ := Color.slopeBound r C D ε
  obtain ⟨l,hl⟩ := exists_nat_gt (2*C / exp (-T-1-Θ))
  have hl' := (div_lt_iff₀ (exp_pos _)).mp hl
  have hC' := zero_lt_one.trans hC
  have hpos : (0:ℝ) < l := pos_of_mul_pos_left (by linarith only [hC',hl']) (exp_pos _).le
  refine ⟨Saddle.colorScale r C D ε,T,Θ,1/(l:ℝ),by positivity,?_⟩
  filter_upwards [ha.eventually (eventually_ge_atTop (r+3)),ha.eventually (eventually_ge_atTop (2*l)),
    hb,hm,hD] with t h₁ h₂ h₃ h₄ h₅
  exact ⟨controls_of_color (src (s t)) hC hε h₁
    (le_mul_of_one_le_left (s t).a_pos.le hC.le) h₃ h₄.1 h₄.2 h₅ hl' h₂,
    controls_of_color (tgt (s t)) hC hε h₁ h₃ h₃ h₄.1 h₄.2 h₅ hl' h₂⟩

theorem color_comparison (hC : 1 < C) (hε : 0 < ε)
    (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hb : ∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a)
    (hm : ∀ᶠ t in atTop, ε*((s t).a:ℝ)*(s t).b ≤ (s t).m ∧ ε*(s t).a ≤ (s t).k)
    (hk : UpperBound (fun t => (s t).k) (fun t => (s t).a))
    (hr : Tendsto (fun t => ((s t).b:ℝ)/(s t).a) atTop (𝓝 1)) :
    Tendsto (fun t => (src (s t)).prefactor/(tgt (s t)).prefactor) atTop (𝓝 1) ∧
      ∀ v : Phases r,
        Tendsto (fun t => (src (s t)).halfForm v-(tgt (s t)).halfForm v) atTop (𝓝 0) := by
  obtain ⟨A,T,Θ,δ,hδ,h⟩ := eventually_controls hC hε ha hb hm hk
  have he := energy_vanish h hC.le hb hδ hr
  have hlarge := ha.eventually (eventually_ge_atTop (r+3))
  have hm' := hm.mono fun _ ht => ht.1
  have hreg : ∀ᶠ t in atTop, (src (s t)).Regular A ∧ (tgt (s t)).Regular A := h.mono fun _ ht => ⟨ht.1.regular,ht.2.regular⟩
  exact ⟨prefactorRatio_from_edge hreg hr (fun i => logRadius_vanish h hδ he hr i)
    (fun _ _ hij => edgeSum_ratio_limit h hδ hC.le hb hlarge hε hm' hr he hij),
    halfForm_vanish h hδ hC.le hb hlarge hε hm' hr he⟩

theorem log_mass_of_fullMass {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ t in atTop, (src (s t)).Regular C ∧ (tgt (s t)).Regular C)
    (hpf : Tendsto (fun t => (src (s t)).prefactor/(tgt (s t)).prefactor) atTop (𝓝 1))
    (hsrc : Tendsto (fun t => (src (s t)).fullMass.re) atTop (𝓝 c))
    (htgt : Tendsto (fun t => (tgt (s t)).fullMass.re) atTop (𝓝 c)) :
    Tendsto (fun t => log (src (s t)).mass - log (tgt (s t)).mass) atTop (𝓝 0) := by
  have hlim := hpf.mul (hsrc.div htgt hc.ne')
  simp only [div_self hc.ne',one_mul] at hlim
  have hl := (continuousAt_log one_ne_zero).tendsto.comp hlim
  simp only [log_one,Function.comp_def,Pi.div_apply] at hl
  refine hl.congr' ?_
  filter_upwards [h,hsrc.eventually (lt_mem_nhds hc),htgt.eventually (lt_mem_nhds hc)] with t hr hs ht
  have hp := (src (s t)).prefactor_pos hr.1
  have hq := (tgt (s t)).prefactor_pos hr.2
  rw [(src _).mass_split hr.1,(tgt _).mass_split hr.2,log_mul hp.ne' hs.ne',log_mul hq.ne' ht.ne',
    log_mul (div_pos hp hq).ne' (div_pos hs ht).ne',log_div hp.ne' hq.ne',log_div hs.ne' ht.ne']
  ring

end
end Foulkes.FixedScale.Diagonal
