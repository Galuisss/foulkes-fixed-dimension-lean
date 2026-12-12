import Foulkes.Transition.ActiveLocal.Estimate
import Foulkes.Transition.ActiveShell.Insertion

namespace Foulkes.FixedScale.Transition.ActiveLocal

open Real MeasureTheory Filter Topology Spatial ActiveShell
open LargeBox (Phases)
open Equiv Walls
open scoped Classical
noncomputable section

variable {r : ℕ} {s : ℕ → Sample r} {M : ℝ}
variable {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}

def ShellEstimate (x : Sample r) (b : ℕ) (M : ℝ) : Prop :=
  ∀ (V : Phases r) (σ : Perm (Fin (r+2))),
    ‖x.orbit true σ V‖ ≤ orbitBound r M*‖V‖ →
    ∀ δ ∈ Set.Icc (0:ℝ) (1/4), ∀ p ∈ disk (x.z.v ∘ σ) (slack x.z.v ∘ σ) (δ/(1+‖V‖^2)),
      ‖insertion x.d b x.u (x.psi true V) (x.phi true V) p-1‖ ≤
        (x.d:ℝ)^(-(1:ℝ)/3)*(1+‖V‖^2)

set_option maxHeartbeats 500000 in
private theorem integrable_shell (x : Sample r) (b : ℕ) (hu : x.u < 0) :
    Integrable (insertedKernel x (insertion x.d b x.u)) := by
  refine integrable_insertedKernel x (insertion x.d b x.u) ?_
  have harg : Continuous (fun v : Phases r => (v 0, fun i : Fin (r+2) => v i.succ)) :=
    (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)
  have hp (i : Fin (r+2)) : (base x.z.v i).re < 0 := by
    simpa only [base,Complex.ofReal_re] using x.z.neg i
  have h0 := insertion_continuous (k:=r+2) (p:=base x.z.v) (u:=x.u) hu hp x.d b
  change Continuous ((fun θ : ℝ × (Fin (r+2) → ℝ) =>
    insertion x.d b x.u θ.1 θ.2 (base x.z.v)) ∘ (fun v : Phases r => (v 0, fun i => v i.succ)))
  exact h0.comp harg

set_option maxHeartbeats 600000 in
/-- With a uniform disk error the wall division uses a fixed radius parameter,
so the integral retains the exponent of the pointwise error. -/
theorem eventually_shell_error_on_profile (hr : Regime s M) (hc : CountWindow s true)
    (hd : HeadRoom s true) (hf : Profile s B L) (ho : OddsLimits s)
    (hneg : ∀ᶠ t in atTop, (s t).u < 0) (caps : ℕ → Finset ℕ)
    (he : ∀ᶠ t in atTop, ∀ b ∈ caps t, ShellEstimate (s t) b M) :
    ∃ C ≥ 0, ∀ᶠ t in atTop, ∀ b ∈ caps t,
      ‖(∫ v, insertedKernel (s t) (insertion (s t).d b (s t).u) v) -
        ∫ v, (s t).inversionKernel true v‖ ≤ C*((s t).d:ℝ)^(-(1:ℝ)/3) := by
  obtain ⟨δ,hδ,hδ',K,hK,h⟩ := eventually_integral_perturbation hr hc hd hf ho 1
  refine ⟨K/δ^(wallOrder r),div_nonneg hK (pow_nonneg hδ.le _),?_⟩
  filter_upwards [h,he,hneg,orbit_both (joint:=true) hr] with t h he hu horbit b hb
  let x := s t
  let E : Insertion r := insertion x.d b x.u
  have hrel : Relabels x E (cluster s true) := by
    intro σ ψ φ
    have hh := insertion_comp_perm σ.val x.d b x.u ψ (φ ∘ σ.val.symm) (base x.z.v)
    rwa [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] at hh
  have hbnd := h E hδ le_rfl (Real.rpow_nonneg (Nat.cast_nonneg _) _) hrel (integrable_shell x b hu)
    (fun v _ σ p hp => ⟨insertion_differentiableAt hu (fun i => x.z.neg (σ.val i))
      ((div_le_self hδ.le (le_add_of_nonneg_right (sq_nonneg _))).trans hδ') hp _ _ _ _,
      by simpa only [pow_one] using he b hb v σ.val (horbit σ v).1 δ ⟨hδ.le,hδ'⟩ p hp⟩)
  refine hbnd.trans_eq ?_
  ring

theorem tendsto_shell_error (hr : Regime s M) (hc : CountWindow s true) (hd : HeadRoom s true)
    (ha : Tendsto (fun t => (s t).d) atTop atTop) (hneg : ∀ᶠ t in atTop, (s t).u < 0)
    (b : ℕ → ℕ) (he : ∀ᶠ t in atTop, ShellEstimate (s t) (b t) M) :
    Tendsto (fun t => (∫ v, insertedKernel (s t) (insertion (s t).d (b t) (s t).u) v) -
      ∫ v, (s t).inversionKernel true v) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply eventually_of_subseq
  intro φ hφ
  obtain ⟨ψ,hψ,B,L,hprof⟩ := profile_subsequence (s ∘ φ)
  obtain ⟨τ,hτ,hodds⟩ := odds_subsequence (s ∘ (φ ∘ ψ))
  let k := φ ∘ ψ ∘ τ
  have hk : StrictMono k := hφ.comp (hψ.comp hτ)
  have hh := hk.tendsto_atTop
  obtain ⟨C,hC,ht⟩ := eventually_shell_error_on_profile (hr.comp hk) (hc.comp hk)
    (fun hj => hh.eventually (hd hj)) (hprof.comp hτ) hodds (hh.eventually hneg)
    (fun t => {b (k t)}) (hh.eventually he |>.mono fun t ht j hj => by
      simpa only [Function.comp_apply,Finset.mem_singleton.mp hj] using ht)
  refine ⟨ψ ∘ τ,hψ.comp hτ,?_⟩
  have hl := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp
    (tendsto_natCast_atTop_atTop.comp (ha.comp hh))
  have hC₀ := (tendsto_const_nhds (x:=C)).mul hl
  rw [mul_zero] at hC₀
  filter_upwards [ht,hC₀.eventually (gt_mem_nhds hε)] with t ht hsmall
  rw [dist_zero_right]
  exact (ht _ (Finset.mem_singleton_self _)).trans_lt (by simpa only [Function.comp_apply,neg_div] using hsmall)

end
end Foulkes.FixedScale.Transition.ActiveLocal
