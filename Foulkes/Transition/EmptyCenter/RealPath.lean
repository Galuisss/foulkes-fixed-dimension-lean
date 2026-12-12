import Foulkes.Transition.EmptyCenter.Asymptotic
import Foulkes.Transition.EmptyCurve.Path

namespace Foulkes.FixedScale.Transition.EmptyCenter

open Real Filter Topology Spatial Spatial.Sample Spatial.Saddle Walls
open LargeBox (Phases)
noncomputable section

variable {r : ℕ} {q : CaseSequence r} {z : ℕ → Sample r} {κ ε : ℝ}
variable {w : ℕ → ℝ → Fin (r+2) → ℝ} {s : ℕ → ℝ → ℝ}

private theorem path_center_parameters (hr : Assembly.RangeData q) (he : Assembly.Empty q)
    (h : EmptyCurve.RealPath q z κ ε w s) (θ : ℕ → ℝ) (hθ : ∀ n, θ n ∈ Set.Icc (0:ℝ) 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ c > (0:ℝ), c ≤ 1/8 ∧ ∀ᶠ n in atTop,
      let a : ℝ := (q n).a
      let e := a^(-(8*c))
      let x := z n
      let ν := w n (θ n)
      let s₀ := s n (θ n)
      let ξ₀ := EmptyCurve.tilt (q n) ν s₀ (θ n)
      (2^(r+3) < x.w 0) ∧
      (∀ i, |ν i-x.z.v i| ≤ e*slack x.z.v i) ∧
      (∀ i : Fin (r+1), |ξ₀| ≤ e*slack x.z.v i.succ ∧ a^(-c₀) ≤ e*slack x.z.v i.succ) ∧
      0 ≤ s₀ ∧ s₀ ≤ a ∧ (q n).aScale ≤ (a-s₀)/8 ∧
      axisRadius x (q n).a s₀ ≤ 1/2 ∧ a^(1-c) ≤ x.z.mass 0 ∧
      centerCost x (q n).b e (axisRadius x (q n).a s₀) (axisOccupationBound (q n).b) ≤
        rateConstant r*a^(-(2*c)) := by
  obtain ⟨D₀,δ,hD₀,hδ,hδ₀,hEmpty⟩ := he
  have hH' : UpperBound (fun n => log (q n).a) (fun n => (q n).hScale) :=
    ⟨D₀⁻¹,inv_pos.mpr hD₀,hEmpty.mono fun n hn => (le_inv_mul_iff₀ hD₀).mpr hn.1⟩
  obtain ⟨C₀,D,hC₀,hD,hG⟩ := eventually_emptyReference_geometry q hr.large hr.normal hr.small
    hr.colors hr.scale hr.horizon hH'
  obtain ⟨K,hK,hk⟩ := hr.colors
  obtain ⟨C,hC,hgeom⟩ := ActiveReal.saddle_geometry r 0 hK
  let β := min ε c₀
  let c := min (1/16) (min (β/32) (min (D/128) (D*(2*κ)/32)))
  have hβ : 0 < β := lt_min h.rate_pos hc₀
  have hc : 0 < c := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by
    have := h.buffer_pos
    positivity)))
  have hc' : c ≤ 1/8 := (min_le_left _ _).trans (by norm_num)
  have hcβ : 8*c < β := by
    have h₁ : c ≤ β/32 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h₁,hβ]
  have hcD : 64*c ≤ D := by
    have h₁ : c ≤ D/128 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [h₁,hD]
  have hcκ : 16*c ≤ D*(2*κ) := by
    have h₁ : c ≤ D*(2*κ)/32 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [h₁,mul_pos hD (mul_pos (by norm_num : (0:ℝ)<2) h.buffer_pos)]
  have hRw : ∀ᶠ n in atTop,
      (q n).aScale ≤ C*width (z n).z.v 0 ∧ width (z n).z.v 0 ≤ C*(q n).aScale ∧
      (q n).scale ≤ C*volume (z n).z.v ∧ (q n).m ≤ (z n).w 0 := by
    filter_upwards [hk,hG] with n hk hg
    have ht := hgeom (q n) (h.reference n) (hr.normal n) hk (hg (h.reference n)).1
      (by norm_num : -(0:ℝ) ≤ 0)
    simp only [EmptyCurve.RealPath.reference,EmptyReferenceSample.ref_v] at ht
    have h₁ := ht.2.2.1.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hC.le)
    exact ⟨h₁,ht.2.2.2.1,ht.1,(ActiveReal.loads_bounds (q n) 0).1.trans_eq (congrFun (h.weights n) 0).symm⟩
  have href : ∀ᶠ n in atTop, (z n).d = (q n).a ∧ -1/2 ≤ (z n).z.v 0 ∧
      D*log (q n).a ≤ -(z n).z.v 0*((q n).a:ℝ) :=
    hG.mono fun n hG => ⟨h.degree n,(hG (h.reference n)).2.1,(hG (h.reference n)).2.2.1⟩
  have hs : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1, s n t ≤ (1-2*κ)*((q n).a:ℝ) :=
    h.point.mono fun n hh t ht => (hh t ht).count.2.le
  have hMass := eventually_reference_scale_lower q z hr.large hr.normal hr.horizon hC hc hRw
  have hCost := eventually_centerCost_le_power q z s (fun n => ((q n).a:ℝ)^(-(8*c)))
    hr.large hr.normal hr.scale hr.horizon hC hc (hc'.trans (by norm_num))
    (mul_pos (by norm_num) h.buffer_pos) hcD hcκ hRw href (Eventually.of_forall fun _ => le_rfl) hs
  have hsmall := ((tendsto_rpow_neg_atTop h.rate_pos).comp hr.a_large).eventually_le_const
    (by norm_num : (0:ℝ)<1/4)
  have hLog := ((isLittleO_log_rpow_atTop (sub_pos.mpr hcβ)).comp_tendsto hr.a_large).bound
    (one_div_pos.mpr hC₀)
  have hUnused := hr.H_large.eventually_ge_atTop (4/κ)
  have hRsmall := ((tendsto_rpow_neg_atTop (show 0 < 8*c by positivity)).comp hr.a_large).eventually_le_const
    (by norm_num : (0:ℝ)<1/2)
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [hG,href,h.point,hMass,hCost,hsmall,hLog,hUnused,hRsmall] with
    n hG href hPoint hMass hCost hsmall hLog hUnused hRsmall
  dsimp only
  let a : ℝ := (q n).a
  let x := z n
  let e := a^(-(8*c))
  let ν := w n (θ n)
  let S := s n (θ n)
  let ξ₀ := EmptyCurve.tilt (q n) ν S (θ n)
  have hp := hPoint (θ n) (hθ n)
  have hG := hG (h.reference n)
  have ha₁ : 1 ≤ a := by
    change 1 ≤ ((q n).a:ℝ)
    exact_mod_cast ((by decide : 1 ≤ 2).trans (q n).a_ge_two)
  have ha₀ : 0 < a := (q n).a_pos
  have hnear (i) : |ν i-x.z.v i| ≤ e*slack x.z.v i := by
    have hh := hp.close i
    change |ν i-x.z.v i|/slack x.z.v i ≤ a^(-ε) at hh
    have hε' : a^(-ε) ≤ e := rpow_le_rpow_of_exponent_le ha₁
      (by linarith only [hcβ,min_le_left ε c₀])
    exact (div_le_iff₀ (slack_pos x.z.neg i)).mp (hh.trans hε')
  have hTilt (i : Fin (r+1)) : a^(-β) ≤ e*slack x.z.v i.succ := by
    have hW := (width_anti x.z.neg (x.z.strict.antitone (show (1:Fin (r+2)) ≤ i.succ by
      exact Fin.succ_le_succ_iff.mpr (Fin.zero_le i)))).trans hG.2.2.2.1
    change ‖log a‖ ≤ (1/C₀)*‖a^(β-8*c)‖ at hLog
    rw [norm_of_nonneg (q n).log_a_pos.le,norm_of_nonneg (rpow_nonneg ha₀.le _),
      one_div,inv_mul_eq_div,le_div_iff₀ hC₀,mul_comm] at hLog
    have hW' := hW.trans hLog
    have h := mul_le_mul_of_nonneg_right hW' (rpow_nonneg ha₀.le (-β))
    change (slack x.z.v i.succ)⁻¹*a^(-β) ≤ _ at h
    rw [← rpow_add ha₀,show β-8*c+(-β)=-(8*c) by ring] at h
    rw [mul_comm,← div_eq_mul_inv] at h
    exact (div_le_iff₀ (slack_pos x.z.neg i.succ)).mp h
  have hξ : |ξ₀| ≤ a^(-β) := by
    have hh := hp.small_tilt
    have hs' : 4*a^(-ε) ≤ 1 := by
      change a^(-ε) ≤ 1/4 at hsmall
      linarith only [hsmall]
    calc
      _ ≤ 4*(a^(-ε))^2 := hh
      _ ≤ a^(-ε) := by
        rw [pow_two,← mul_assoc]
        exact mul_le_of_le_one_left (rpow_nonneg ha₀.le _) hs'
      _ ≤ _ := rpow_le_rpow_of_exponent_le ha₁ (by linarith only [min_le_left ε c₀])
  have hξ₂ : a^(-c₀) ≤ a^(-β) := rpow_le_rpow_of_exponent_le ha₁ (by linarith only [min_le_right ε c₀])
  have hS₀ : 0 ≤ S := hp.count.1.le
  have hS₁ : S ≤ (1-2*κ)*a := hp.count.2.le
  have hκ := h.buffer_pos
  have hSa : S ≤ a := hS₁.trans (by nlinarith only [hκ,ha₀])
  have hA : (q n).aScale ≤ (a-S)/8 := by
    have hA₀ := hr.a_scale_pos n
    change 4/κ ≤ a/(q n).aScale at hUnused
    have h₀ := (le_div_iff₀ hA₀).mp hUnused
    have h₁ := mul_le_mul_of_nonneg_right h₀ hκ.le
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hκ.ne'] at h₁
    linarith only [h₁,hS₁]
  have hRa : axisRadius x (q n).a S ≤ 1/2 :=
    le_trans (axisRadius_le_power x (q n).a ha₀ (mul_pos (by norm_num) hκ) hcκ href.2.2
      (q n).log_a_pos.le hS₁) hRsmall
  exact ⟨by rw [h.weights n]; exact hG.1,hnear,fun i => ⟨hξ.trans (hTilt i),hξ₂.trans (hTilt i)⟩,
    hS₀,hSa,hA,hRa,hMass.2.2,hCost (θ n) (hθ n)⟩


private theorem head_phase_small (q : Configuration r) (x : Sample r) {c : ℝ} (hc : c ≤ 1/8)
    (hm : (q.a:ℝ)^(1-c) ≤ x.z.mass 0) (V : Phases r) (hV : ‖V‖ ≤ (q.a:ℝ)^(c/2)) :
    |x.phi false V 0| ≤ -x.z.v 0 := by
  have ha : 1 ≤ (q.a:ℝ) := by exact_mod_cast ((by decide : 1 ≤ 2).trans q.a_ge_two)
  have hs : (q.a:ℝ)^(c/2) ≤ √(x.z.mass 0) := by
    refine le_trans (rpow_le_rpow_of_exponent_le ha (by linarith : c/2 ≤ (1-c)*(1/2))) ?_
    rw [rpow_mul q.a_pos.le,← sqrt_eq_rpow]
    exact sqrt_le_sqrt hm
  have hv : |V ((0:Fin (r+2)).succ)| ≤ √(x.z.mass 0) :=
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm V ((0:Fin (r+2)).succ) :
      |V ((0:Fin (r+2)).succ)| ≤ ‖V‖).trans (hV.trans hs)
  rw [x.phase_step false V 0,← div_eq_mul_one_div]
  exact (mul_le_of_le_one_left (slack_pos x.z.neg 0).le
    ((div_le_one (sqrt_pos.mpr (x.z.mass_pos 0))).mpr hv)).trans (slack_le x.z.v 0)

private theorem orbit_refl (x : Sample r) (V : Phases r) :
    x.orbit false (Equiv.refl _) V = V := by
  funext i
  have hi : (extend (Equiv.refl (Fin (r+2)))).symm i = i := by
    cases i using Fin.cases <;> simp [extend]
  rw [Sample.orbit,hi,x.z.scale_eval,← mul_div_assoc,mul_div_cancel_left₀ _ (x.z.sizes_pos _ _).ne']

/-- At a fixed interpolation parameter at each index, the real centered
exponent converges to the reference exponent on every fixed scaled phase.
Its exponential obeys the reference integrable envelope both on a fixed
principal disk and on the shrinking disks for the moving complex count. -/
theorem realPath_center_envelope (hr : Assembly.RangeData q) (he : Assembly.Empty q)
    (h : EmptyCurve.RealPath q z κ ε w s) (θ : ℕ → ℝ) (hθ : ∀ n, θ n ∈ Set.Icc (0:ℝ) 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ δ₁ > (0:ℝ), ∃ τ₀ > (0:ℝ),
      (∀ V : Phases r,
        Tendsto (fun n => mixedCenter (q n) (θ n) (s n (θ n))
          (EmptyCurve.tilt (q n) (w n (θ n)) (s n (θ n)) (θ n)) (base (w n (θ n)))
          ((z n).phi false V) - (z n).z.localLog false V) atTop (𝓝 0)) ∧
      ∀ τ ∈ Set.Ioc (0:ℝ) τ₀, ∀ N : ℕ,
        ∃ D > (0:ℝ), ∀ᶠ n in atTop, ∀ V ∈ (z n).inversionDomain false,
          ‖V‖ ≤ ((q n).a:ℝ)^τ → ∀ σ : cluster z false,
          (∀ p ∈ disk (w n (θ n) ∘ σ.val) (slack (z n).z.v ∘ σ.val) (δ₁/(1+‖V‖^2)),
            ‖Complex.exp (mixedCenter (q n) (θ n) (s n (θ n))
              (EmptyCurve.tilt (q n) (w n (θ n)) (s n (θ n)) (θ n)) p ((z n).phi false V))‖ *
                padding false V ≤ D/(1+‖V‖^2)^N) ∧
          (∀ S Ξ : ℂ, ‖S-(s n (θ n):ℂ)‖ ≤ (q n).aScale → ‖Ξ‖ ≤ ((q n).a:ℝ)^(-c₀) →
            ∀ p ∈ disk (w n (θ n) ∘ σ.val) (slack (z n).z.v ∘ σ.val)
              (((q n).a:ℝ)^(-τ)/(1+‖V‖^2)),
              ‖Complex.exp (mixedCenter (q n) (θ n) S Ξ p ((z n).phi false V))‖ *
                padding false V ≤ D/(1+‖V‖^2)^N) := by
  obtain ⟨c,hc,hc',hparam⟩ := path_center_parameters hr he h θ hθ hc₀
  let K := orbitBound r 0
  let J := 16*spectralCost r 0*(r+3:ℝ)
  let δ := min (1/16) (1/(4*K^2*J))
  have hK : 0 < K := zero_lt_one.trans_le (orbitBound_ge r 0)
  have hJ : 0 < J := by have := upper_pos r 0; unfold J; positivity
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ ≤ 1/16 := min_le_left _ _
  have hδK : K^2*(δ*J) ≤ 1/4 := by
    have he : δ ≤ 1/(4*K^2*J) := min_le_right _ _
    have hh := (le_div_iff₀ (by positivity : 0<4*K^2*J)).mp he
    nlinarith only [hh]
  refine ⟨δ,hδ,c/2,half_pos hc,?_,?_⟩
  · intro V
    have hslow := ((tendsto_rpow_neg_atTop (show (0:ℝ)<2*c by positivity)).comp hr.a_large).const_mul
      (rateConstant r*‖V‖^2)
    rw [mul_zero] at hslow
    refine squeeze_zero_norm' ?_ hslow
    have hphase := ((tendsto_rpow_atTop (half_pos hc)).comp hr.a_large).eventually_ge_atTop ‖V‖
    have he := ((tendsto_rpow_neg_atTop (show (0:ℝ)<8*c by positivity)).comp hr.a_large).eventually_le_const
      (by norm_num : (0:ℝ)<1/8)
    filter_upwards [hparam,hphase,he] with n hparam hV he
    obtain ⟨hw,hnear,hξ,hs₀,hs₁,hS,hR,hm,hCost⟩ := hparam
    let x := z n
    let ν := w n (θ n)
    let a : ℝ := (q n).a
    let e := a^(-(8*c))
    let S := s n (θ n)
    let Ξ : ℂ := EmptyCurve.tilt (q n) ν S (θ n)
    have hp : base ν ∈ disk (ν ∘ (Equiv.refl _)) (slack x.z.v ∘ (Equiv.refl _)) (0/(1+‖V‖^2)) := by
      intro i
      simp [base]
    have hξ' (i : Fin (r+1)) : ‖Ξ‖ ≤ e*slack x.z.v i.succ := by
      simpa only [Ξ,Complex.norm_real,Real.norm_eq_abs] using (hξ i).1
    have hE : 0/(1+‖V‖^2)+e ≤ 1/8 := by
      change e ≤ 1/8 at he
      simpa only [zero_div,zero_add] using he
    have he := mixedCenter_error_on_actual_disk x (q n) (h.degree n) (h.reference_tilt n)
      hw ν (hθ n) (Equiv.refl _) rfl V (K:=1) (by rw [orbit_refl,one_mul]) (rpow_nonneg (q n).a_pos.le _)
      (le_refl 0) hE hnear hp (S:ℂ) Ξ S hs₀ hs₁ (by rw [sub_self,norm_zero]; positivity)
      hξ' hR (head_phase_small (q n) x hc' hm V hV)
    rw [orbit_refl] at he
    simp only [one_pow,one_mul,zero_mul,mul_zero,add_zero] at he
    exact he.trans ((mul_le_mul_of_nonneg_right hCost (sq_nonneg _)).trans_eq (by
      change rateConstant r*a^(-(2*c))*‖V‖^2 = rateConstant r*‖V‖^2*a^(-(2*c))
      ring))
  · intro τ hτ N
    obtain ⟨D,hD,henv⟩ := center_orbit_envelope (h.regime hr) N
    refine ⟨exp 1*D,mul_pos (exp_pos _) hD,?_⟩
    have hδ₂ := ((tendsto_rpow_neg_atTop hτ.1).comp hr.a_large).eventually_le_const hδ
    have he := ((tendsto_rpow_neg_atTop (show (0:ℝ)<8*c by positivity)).comp hr.a_large).eventually_le_const
      (by norm_num : (0:ℝ)<1/16)
    have hErr := (((tendsto_rpow_neg_atTop hc).comp hr.a_large).const_mul
      (K^2*rateConstant r))
    rw [mul_zero] at hErr
    have hErr := hErr.eventually_le_const (by norm_num : (0:ℝ)<1/2)
    filter_upwards [hparam,hδ₂,he,hErr,henv,orbit_both (joint:=false) (h.regime hr)]
      with n hparam hδ₂ he hErr henv hor V hDom hV σ
    obtain ⟨hw,hnear,hξ,hs₀,hs₁,hS,hR,hm,hCost⟩ := hparam
    let x := z n
    let ν := w n (θ n)
    let a : ℝ := (q n).a
    let e := a^(-(8*c))
    let S₀ := s n (θ n)
    let Ξ₀ : ℂ := EmptyCurve.tilt (q n) ν S₀ (θ n)
    have ha : 1 ≤ a := by
      change 1 ≤ ((q n).a:ℝ)
      exact_mod_cast ((by decide : 1 ≤ 2).trans (q n).a_ge_two)
    have hV' : ‖V‖ ≤ a^(c/2) := hV.trans (rpow_le_rpow_of_exponent_le ha hτ.2)
    have hφ := head_phase_small (q n) x hc' hm V hV'
    have hH : 1 ≤ 1+‖V‖^2 := le_add_of_nonneg_right (sq_nonneg _)
    have heDisk : δ/(1+‖V‖^2)+e ≤ 1/8 := by
      have h₀ := (div_le_self hδ.le hH).trans hδ'
      change e ≤ 1/16 at he
      linarith only [h₀,he]
    have hsigma := σ.property.1.resolve_left (by decide)
    have hErr' : K^2*(centerCost x (q n).b e (axisRadius x (q n).a S₀) (axisOccupationBound (q n).b)
          *‖V‖^2 + J*δ) ≤ 1 := by
      have hV₂ : ‖V‖^2 ≤ a^c := by
        refine (pow_le_pow_left₀ (norm_nonneg _) hV' 2).trans_eq ?_
        rw [← rpow_mul_natCast (q n).a_pos.le]
        congr 1
        push_cast
        ring
      have hh := mul_le_mul hCost hV₂ (sq_nonneg _) (by
        have := rateConstant_pos r
        positivity)
      have hE : K^2*(centerCost x (q n).b e (axisRadius x (q n).a S₀) (axisOccupationBound (q n).b)
          *‖V‖^2) ≤ 1/2 := by
        refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
        change K^2*rateConstant r*a^(-c) ≤ 1/2 at hErr
        refine le_trans (le_of_eq ?_) hErr
        rw [mul_assoc (rateConstant r),← rpow_add (q n).a_pos,
          show -(2*c)+c = -c by ring,← mul_assoc]
      nlinarith only [hE,hδK]
    have hBound (S Ξ : ℂ) (hS' : ‖S-(S₀:ℂ)‖ ≤ (a-S₀)/8)
        (hΞ' : ∀ i : Fin (r+1), ‖Ξ‖ ≤ e*slack x.z.v i.succ)
        (p : Fin (r+2) → ℂ)
        (hp : p ∈ disk (ν ∘ σ.val) (slack x.z.v ∘ σ.val) (δ/(1+‖V‖^2))) :
        ‖Complex.exp (mixedCenter (q n) (θ n) S Ξ p (x.phi false V))‖*padding false V ≤
          exp 1*D/(1+‖V‖^2)^N := by
      have hE := mixedCenter_error_on_actual_disk x (q n) (h.degree n) (h.reference_tilt n)
        hw ν (hθ n) σ.val hsigma V (K:=K) (hor σ V).1 (rpow_nonneg (q n).a_pos.le _) hδ.le heDisk hnear hp
        S Ξ S₀ hs₀ hs₁ hS' hΞ' hR hφ
      have hU : ‖mixedCenter (q n) (θ n) S Ξ p (x.phi false V) -
          x.z.localLog false (x.orbit false σ.val V)‖ ≤ 1 :=
        hE.trans (by
          change K^2*(centerCost x (q n).b e (axisRadius x (q n).a S₀) (axisOccupationBound (q n).b)
            *‖V‖^2 + 16*δ*spectralCost r 0*(r+3:ℝ)) ≤ 1
          rw [show 16*δ*spectralCost r 0*(r+3:ℝ) = J*δ by unfold J; ring]
          exact hErr')
      exact ((henv V hDom σ _ 1 hU le_rfl).1).trans_eq (by ring)
    refine ⟨fun p hp => hBound S₀ Ξ₀ (by rw [sub_self,norm_zero]; positivity)
      (fun i => by simpa only [Ξ₀,Complex.norm_real,Real.norm_eq_abs] using (hξ i).1) p hp, ?_⟩
    intro S Ξ hS' hΞ' p hp
    apply hBound S Ξ (hS'.trans hS) (fun i => hΞ'.trans (hξ i).2) p
    intro i
    exact (hp i).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδ₂
      (zero_lt_one.trans_le hH).le) (slack_pos x.z.neg (σ.val i)).le)

end
end Foulkes.FixedScale.Transition.EmptyCenter
