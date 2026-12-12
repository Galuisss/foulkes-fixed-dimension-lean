import Foulkes.Transition.EmptyExpansion.Parameters
import Foulkes.Transition.EmptyExpansion.RealWindow
import Foulkes.Transition.EmptyCenter.RealPath
import Foulkes.Transition.EmptyOuter.Path
import Foulkes.Transition.EmptyCurve.Comparison

namespace Foulkes.FixedScale.Transition.EmptyExpansion
open Filter Topology Finset Real CountCurve
noncomputable section
variable {r k : ℕ}
open Spatial EmptySign EmptyCenter EmptyMoments EmptyTaylor EmptyCurve EmptyLocal
open LargeBox (Phases)
open LargeBox.Saddle (chord norm_chord)
variable {q : CaseSequence r} {z : ℕ → Sample r} {κ e : ℝ}
    {w : ℕ → ℝ → Fin (r+2) → ℝ} {s : ℕ → ℝ → ℝ}
    (hr : Assembly.RangeData q) (he : Assembly.Empty q) (H : RealPath q z κ e w s)
    (θ : ℕ → ℝ) (hθ : ∀ n, θ n ∈ Set.Icc (0:ℝ) 1)

open Walls Equiv

theorem choose_measurable {ν : ℕ → Fin (r+2) → ℝ} {P : ℕ → ChamberAmplitude r → Prop}
    (h : ∀ᶠ n in atTop, ∃ F : ChamberAmplitude r, Measurable (fun V => F V (base (ν n))) ∧ P n F) :
    ∃ F : ℕ → ChamberAmplitude r, (∀ n, Measurable (fun V => F n V (base (ν n)))) ∧
      ∀ᶠ n in atTop, P n (F n) := by
  classical
  let E n := ∃ F : ChamberAmplitude r, Measurable (fun V => F V (base (ν n))) ∧ P n F
  let F (n : ℕ) := if hn : E n then Classical.choose hn else (0 : ChamberAmplitude r)
  refine ⟨F,fun n => ?_,h.mono fun n hn => ?_⟩
  · by_cases hn : E n
    · simp only [F,dite_eq_left hn]
      exact (Classical.choose_spec hn).1
    · simp only [F,dite_eq_right hn,Pi.zero_apply]
      exact measurable_const
  · simp only [F,dite_eq_left (show E n from hn)]
    exact (Classical.choose_spec hn).2

include hr he H hθ in
theorem integral_limit {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}
    (hp : Profile z B L) (ho : OddsLimits z) (Q : Phases r → ℝ)
    (hQ : ∀ V, Tendsto (fun n => (z n).z.halfForm false V) atTop (𝓝 (Q V))) :
    ∃ c > (0:ℝ), Tendsto (fun n => actualIntegral (q n) (cutoff (q n) κ) (z n)
      (w n (θ n)) (s n (θ n)) (θ n)) atTop (𝓝 c) := by
  let ν n := w n (θ n)
  let b n := s n (θ n)
  let ξ n := tilt (q n) (ν n) (b n) (θ n)
  let ω n := actualInsertion (q n) (ν n) (b n) (θ n)
  let S n := EmptyEndpoints.action (q n) (z n).w (ν n) (b n) (θ n)
  let J n := cutoff (q n) κ
  let G := cluster z true
  have hf := fixes_head hr H
  let restrict (σ : G) : cluster z false := ⟨σ.val,Or.inr (hf σ),σ.property.2⟩
  have hn := near hr H θ hθ
  obtain ⟨d,hd,hg⟩ := small_tilt_radius hr he H θ hθ
  obtain ⟨c,ε,hc,hε,hε',hs⟩ := disk_saving hr he H θ hθ
  obtain ⟨α,hα,β,hβ,hl,hEnv⟩ := realPath_center_envelope hr he H θ hθ hd
  obtain ⟨u,hu,hwin⟩ := eventually_realWindow_approximation q z κ e w s hr he H θ hθ
  obtain ⟨γ,hγ,_,hclose⟩ := eventually_mixed_swaps ho hn
  let δ := min γ (min α (1/16))
  have hδ : 0 < δ := lt_min hγ (lt_min hα (by norm_num))
  have hδα : δ ≤ α := min_le_of_right_le (min_le_left _ _)
  have hδγ : δ ≤ γ := min_le_left _ _
  have hδ' : δ ≤ 1/16 := min_le_of_right_le (min_le_right _ _)
  let τ := min (min u β) (ε/(wallDegree r+1:ℝ))
  have ht : 0 < τ := lt_min (lt_min hu hβ) (by positivity)
  have ht' : τ*((wallDegree r:ℝ)+1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hte : τ ≤ ε := by linarith only [ht',mul_nonneg ht.le (Nat.cast_nonneg (α:=ℝ) (wallDegree r))]
  have htu : τ ≤ u := min_le_of_left_le (min_le_left _ _)
  have htβ : τ ≤ β := min_le_of_left_le (min_le_right _ _)
  have htε : τ*wallDegree r < ε := by linarith only [ht,ht']
  let a (n : ℕ) : ℝ := (q n).a
  let R n := a n^τ
  let δ₂ n := a n^(-τ)/2
  obtain ⟨D,hD,hEnv⟩ := hEnv τ ⟨ht,htβ⟩ (decayOrder r)
  let ε₂ n := D*a n^(-ε)
  obtain ⟨N,hTail⟩ := H.integral_central_tendsto_zero hr θ hθ τ
  obtain ⟨k,hk⟩ := hwin τ ⟨ht,htu⟩ N
  let A n := carrier (z n) (q n) (θ n) (b n) (ξ n) (base (ν n))
  let P n := primary (z n) (q n) (θ n) (b n) (ξ n)
  let F₀ n V := correctionTerm (z n) (q n) (θ n) (b n) (ξ n) (base (ν n)) V k (ω n)
  have hcond := eventual_disk_conditions hr H θ hθ hc ht (hte.trans hε')
  have hP : ∀ᶠ n in atTop, DiskAmplitude (z n) (ν n) G (R n) δ D (P n) := by
    filter_upwards [H.point,hcond,hEnv] with n hp hc hE
    have cp := (hp _ (hθ n)).countPoint H.buffer_pos.le (hθ n)
    apply primary_disk cp.high cp.tilt hf hc.1 hδ hδ'
    exact fun V hv hv' σ p h => (hE V hv hv' (restrict σ)).1 p (shrink hδα h)
  have hF : ∀ᶠ n in atTop, ∃ F : ChamberAmplitude r, Measurable (fun V => F V (base (ν n))) ∧
      (∀ V, F V (base (ν n)) = F₀ n V*padding (V 0)) ∧
      DiskAmplitude (z n) (ν n) G (R n) (δ₂ n) (ε₂ n) F := by
    filter_upwards [H.point,hcond,hEnv,hg,hs τ ⟨ht,hte⟩ k] with n hp hw hE hg hs
    have hm : movingBound (z n) (q n) (ν n) (θ n) (b n) G (R n) (a n^(-τ)) (a n^(-d)) D :=
      fun V hv hv' σ => (hE V hv hv' (restrict σ)).2
    obtain ⟨F,hc,hf⟩ := moving_disk (hp _ (hθ n)) (hθ n) H.buffer_pos hc (hr.a_scale_pos n)
      hf hw.1 hw.2.1 hw.2.2.1 (le_min_iff.mp hg).2 (le_min_iff.mp hg).1 hw.2.2.2 hm hD hs
    exact ⟨F,hc.1,hc.2,hf⟩
  obtain ⟨F,hFm,hF⟩ := choose_measurable hF
  have hT := hTail A F₀ F (by
    filter_upwards [hk,hF] with n hk hF V hv
    exact ⟨hF.1 V,hk V (in_central hv.2)⟩)
  let Z n V := mixedCenter (q n) (θ n) (b n) (ξ n) (base (ν n)) ((z n).phi false V)
  have hw : CountWindow z false := by constructor <;> simp
  have hR : Tendsto R atTop atTop := (tendsto_rpow_atTop ht).comp hr.a_large
  obtain ⟨m,hm,hm'⟩ := integral_actualKernelAt_limit hp (H.regime hr) hn
    (H.eventually_strictAnti hr θ hθ) R hR P F A Q
    (fun n => measurable_carrier _ _ _ _ _ _) hFm hδ (hδ'.trans (by norm_num)) hD.le
    (hclose.mono fun _ hc i j hij h => hc i j hij (h.trans hδγ))
    (Eventually.of_forall fun _ _ _ => rfl) hP
    (MeasureTheory.ae_of_all _ fun V _ => mixedAmplitude_limit hp (H.regime hr) hw Z Q hQ V (hl V))
    δ₂ ε₂ (wall_saving hr D htε) (by
      filter_upwards [hF,((tendsto_rpow_neg_atTop ht).comp hr.a_large).eventually_le_const hδ]
        with n hF hn
      have hp := rpow_pos_of_pos (q n).a_pos (-τ)
      exact ⟨half_pos hp,(half_le_self hp.le).trans hn,
        mul_nonneg hD.le (rpow_nonneg (q n).a_pos.le _),hF.2⟩)
    q J θ S ω (H.integral_outer_tendsto_zero hr θ hθ ht) hT
  have ht := (Complex.continuous_re.tendsto _).comp hm'
  rw [Complex.ofReal_re] at ht
  exact ⟨m,hm,ht⟩

theorem integral_input (r : ℕ) : IntegralInput r := by
  intro q z κ e w s hr he H θ hθ
  obtain ⟨φ,hφ,B,L,h⟩ := profile_subsequence z
  obtain ⟨ψ,hψ,Q,hQ⟩ := Saddle.form_subsequence false (fun n => (z (φ n)).z)
    ((H.regime hr).comp hφ).regular
  obtain ⟨τ,hτ,ho⟩ := odds_subsequence (z ∘ (φ ∘ ψ))
  have ha := hφ.comp (hψ.comp hτ)
  refine ⟨_,ha,?_⟩
  exact integral_limit (hr.comp ha.tendsto_atTop) (he.comp ha.tendsto_atTop)
    (H.comp ha.tendsto_atTop) (θ ∘ (φ ∘ ψ ∘ τ)) (fun _ => hθ _) (h.comp (hψ.comp hτ)) ho Q
    (fun V => (hQ V).comp hτ.tendsto_atTop)

end
end Foulkes.FixedScale.Transition.EmptyExpansion
