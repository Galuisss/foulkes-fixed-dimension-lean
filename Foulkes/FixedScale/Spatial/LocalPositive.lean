import Foulkes.FixedScale.Spatial.Domination
import Foulkes.FixedScale.Spatial.InversionBounds

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Saddle Transition
open LargeBox (Phases jump)
open LargeBox.Saddle (chord chord_zero norm_chord chord_bound)
open scoped Classical
noncomputable section
variable {r : ℕ} {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}
    {i j : Fin (r+2)} {M : ℝ} {joint : Bool}
open Diagonal Sample
open LargeBox (window atomPhase)
open MeasureTheory

theorem Profile.integral_principal (h : Profile s B L) (hr : Regime s M) (hc : CountWindow s joint)
    (hd : HeadRoom s joint) {q : Phases r → ℝ}
    (hq : ∀ v, Tendsto (fun t => (s t).z.halfForm joint v) atTop (𝓝 (q v))) :
    (∀ᶠ t in atTop, Integrable ((s t).principal joint B)) ∧
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun t => ∫ v,(s t).principal joint B v) atTop (𝓝 (c:ℂ)) := by
  have hn : r+3 < 2*(r+3) := by omega
  obtain ⟨C,_,he⟩ := h.envelope hr hc hd (r+3)
  have hi := integrable_weight C hn
  have hm (t) := ((s t).principal_measurable joint B).aestronglyMeasurable
    (μ:=MeasureTheory.volume)
  have ht := h.principal_limit hr hc hq
  refine ⟨he.mono fun t he => hi.mono' (hm t) (ae_of_all _ he),?_⟩
  have hk : Integrable (model joint B L q) := by
    apply hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ht)
    exact ht.mono fun v hv => le_of_tendsto hv.norm (he.mono fun _ hh => hh v)
  obtain ⟨c,hc',hc''⟩ := model_pos joint (h.strict hr) hk
  refine ⟨c,hc',?_⟩
  rw [← hc'']
  exact tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hm)
    (he.mono fun _ hh => ae_of_all _ hh) hi ht

/-- The alternating remainder vanishes in L¹, including the entire complement
of the central angular box. -/
theorem Profile.integral_inversion (h : Profile s B L) (hr : Regime s M) (hc : CountWindow s joint)
    (hd : HeadRoom s joint) (hu : joint = false → ∀ᶠ t in atTop, (s t).u = 0)
    (hs : OddsLimits s) {q : Phases r → ℝ}
    (hq : ∀ v, Tendsto (fun t => (s t).z.halfForm joint v) atTop (𝓝 (q v))) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun t => ∫ v,(s t).inversionKernel joint v) atTop (𝓝 (c:ℂ)) := by
  obtain ⟨hi,c,hp,ht⟩ := h.integral_principal hr hc hd hq
  have hn : r+3 < 2*(r+3) := by omega
  obtain ⟨C,_,he⟩ := error_envelope h hr hc hd hs (r+3)
  have hi' := integrable_weight C hn
  have hb : Tendsto (fun t => (∫ v,(s t).inversionKernel joint v) -
      ∫ v,(s t).principal joint B v) atTop (𝓝 0) := by
    have hl := (h.stepsize_zero hr).mul_const (∫ v : Phases r, C/(1+‖v‖^2)^(r+3))
    rw [zero_mul] at hl
    refine squeeze_zero_norm' ?_ hl
    filter_upwards [hi,he,eventually_all.mpr hu] with t hi he hu
    obtain ⟨_,hh⟩ := (s t).integral_error joint (cluster s joint) (fun σ _ => h.fixes hr σ)
      (fun σ => σ.property.1) ((s t).integrable_inversionKernel joint hu) hi
    rw [← hh,← integral_const_mul]
    exact norm_integral_le_of_norm_le (hi'.const_mul _) (ae_of_all _ he)
  exact ⟨c,hp,by simpa only [sub_add_cancel,zero_add] using hb.add ht⟩

theorem inversion_subsequence (hr : Regime s M) (hc : CountWindow s joint)
    (hd : HeadRoom s joint) (hu : joint = false → ∀ᶠ t in atTop, (s t).u = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℝ, 0 < c ∧
      Tendsto (fun t => ∫ v,(s (φ t)).inversionKernel joint v) atTop (𝓝 (c:ℂ)) := by
  obtain ⟨φ,hφ,B,L,h⟩ := profile_subsequence s
  obtain ⟨ψ,hψ,q,hq⟩ := form_subsequence joint (fun t => (s (φ t)).z) (hr.comp hφ).regular
  obtain ⟨τ,hτ,hs⟩ := odds_subsequence (s ∘ (φ ∘ ψ))
  have ha := hφ.comp (hψ.comp hτ)
  refine ⟨_,ha,?_⟩
  exact (h.comp (hψ.comp hτ)).integral_inversion (hr.comp ha) (hc.comp ha)
    (fun hj => ha.tendsto_atTop.eventually (hd hj))
    (fun hj => ha.tendsto_atTop.eventually (hu hj)) hs
    (q:=q) (fun v => (hq v).comp hτ.tendsto_atTop)

theorem inversion_mass_lower (hr : Regime s M) (hc : CountWindow s joint)
    (hd : HeadRoom s joint) (hu : joint = false → ∀ᶠ t in atTop, (s t).u = 0)
    (hdg : Tendsto (fun t => (s t).d) atTop atTop) :
    ∀ᶠ t in atTop, exp (-log ((s t).d:ℝ)) ≤ (∫ v,(s t).inversionKernel joint v).re := by
  have he : Tendsto (fun t => exp (-log ((s t).d:ℝ))) atTop (𝓝 0) := by
    refine (tendsto_natCast_atTop_atTop.comp hdg).inv_tendsto_atTop.congr' ?_
    filter_upwards [hdg.eventually (eventually_gt_atTop 0)] with t ht
    rw [exp_neg,exp_log (Nat.cast_pos.mpr ht)]
    rfl
  apply eventually_of_subseq
  intro φ hφ
  obtain ⟨ψ,hψ,c,hp,ht⟩ := inversion_subsequence (hr.comp hφ) (hc.comp hφ)
    (fun hj => hφ.tendsto_atTop.eventually (hd hj)) (fun hj => hφ.tendsto_atTop.eventually (hu hj))
  refine ⟨ψ,hψ,?_⟩
  have hh := (Complex.continuous_re.tendsto _).comp ht
  rw [Complex.ofReal_re] at hh
  filter_upwards [hh.eventually (lt_mem_nhds (half_lt_self hp)),
    (he.comp (hφ.comp hψ).tendsto_atTop).eventually (gt_mem_nhds (half_pos hp))] with t ht hu
  exact (hu.trans ht).le

def lossDegree (r : ℕ) : ℝ := 2*(prefactorDegree r:ℝ)+1

theorem lossDegree_pos (r : ℕ) : 0 < lossDegree r := by unfold lossDegree;positivity

/-- Uniform local lower bound for both coefficient extractions. -/
theorem inversion_lower (hr : Regime s M) (hc : CountWindow s joint)
    (hd : HeadRoom s joint) (hu : joint = false → ∀ᶠ t in atTop, (s t).u = 0)
    (hdg : Tendsto (fun t => (s t).d) atTop atTop)
    (hw : ∀ᶠ t in atTop, (s t).w 0 ≤ ((s t).d:ℝ)^2) :
    ∀ᶠ t in atTop,
      exp (objective (parts (r+2) (s t).d 2) (s t).u (s t).w (s t).z.v -
        (if joint then (s t).u * (s t).n else 0) - lossDegree r*log (s t).d) ≤
        (s t).inversionPrefactor joint*(∫ v,(s t).inversionKernel joint v).re := by
  filter_upwards [hr.order,hw,inversion_mass_lower hr hc hd hu hdg] with t hl ht he
  have hp := (s t).inversionPrefactor_polynomial joint hl ht
  refine le_trans (le_of_eq ?_) (mul_le_mul hp he (exp_pos _).le ((s t).inversionPrefactor_pos _).le)
  rw [← exp_add]
  simp only [objective,mul_neg,sum_neg_distrib,lossDegree,inversionPressure]
  congr 1
  split <;> ring

end
end Foulkes.FixedScale.Spatial
