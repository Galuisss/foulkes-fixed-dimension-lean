import Foulkes.Transition.ActiveLocal.Perturbation
import Foulkes.FixedScale.Spatial.LocalPositive

namespace Foulkes.FixedScale.Transition.ActiveLocal

open Finset Real MeasureTheory Filter Topology Spatial
open LargeBox (Phases)
open Equiv Walls Spatial.Sample
open scoped Classical
noncomputable section

variable {r : ℕ} {s : ℕ → Sample r} {M : ℝ}
variable {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}

theorem eventually_integral_perturbation (hr : Regime s M) (hc : CountWindow s true)
    (hd : HeadRoom s true) (hf : Profile s B L) (ho : OddsLimits s) (m : ℕ) :
    ∃ δ₀ > 0, δ₀ ≤ (1:ℝ)/4 ∧ ∃ C ≥ 0, ∀ᶠ t in atTop,
      ∀ (E : Insertion r) {δ ε : ℝ}, 0 < δ → δ ≤ δ₀ → 0 ≤ ε →
        Relabels (s t) E (cluster s true) → Integrable (insertedKernel (s t) E) →
        (∀ v ∈ (s t).inversionDomain true, ∀ (σ : cluster s true),
          ∀ p ∈ disk ((s t).z.v ∘ σ.val) (slack (s t).z.v ∘ σ.val) (δ/(1+‖v‖^2)),
            DifferentiableAt ℂ (E ((s t).psi true v) ((s t).phi true v)) p ∧
            ‖E ((s t).psi true v) ((s t).phi true v) p-1‖ ≤ ε*(1+‖v‖^2)^m) →
        ‖(∫ v, insertedKernel (s t) E v) - ∫ v, (s t).inversionKernel true v‖ ≤
          C*ε/δ^(wallOrder r) := by
  have hb := budget_pos r M
  have hδ₁ : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ≤ 1/4 :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by norm_num : (0:ℝ)<1/4))
  have hδ₂ : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ*budget r M ≤ 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (div_pos zero_lt_one hb))).mono
      fun δ hδ => (le_div_iff₀ hb).mp hδ
  have hpos : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ₀,hδ₀,hδ₁,hδ₂,hs⟩ := (hpos.and (hδ₁.and (hδ₂.and (ho.swaps true)))).exists
  obtain ⟨K,hK,hlog⟩ := orbit_envelope hr hc hd hδ₀ hδ₁ hδ₂
    ((r+2)+wallOrder r+m+(r+3)+wallOrder r)
  refine ⟨δ₀,hδ₀,hδ₁,perturbationConstant r K,perturbationConstant_nonneg K hK.le,?_⟩
  filter_upwards [hs,hlog,disk_inclusion (s:=s) (joint:=true) hδ₀ hδ₁,hf.inside hr true]
    with t hs he hdisk hinside E δ ε hp hδ hε hrel hi hE
  have hdisk' (v : Phases r) (σ : cluster s true) :
      disk ((s t).z.v ∘ σ.val) (slack (s t).z.v ∘ σ.val) (δ/(1+‖v‖^2)) ⊆
      disk ((s t).z.v ∘ σ.val) (slack (s t).z.v ∘ σ.val) (δ₀/(1+‖v‖^2)) := by
    intro p hp i
    exact (hp i).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδ (by positivity))
      (slack_pos (s t).z.neg (σ.val i)).le)
  refine integral_perturbation (s t) E (cluster s true) hp (hδ.trans hδ₁) hK.le hε
    (fun i j hij hij' => hs i j hij (Or.inl rfl) (hij'.trans hδ)) hrel hi hinside
    (fun v σ => (hdisk' v σ).trans (hdisk v σ)) ?_ hE
  intro v hv σ p hp
  simpa only [padding,ite_true,mul_one] using he v hv σ p (hdisk' v σ hp)

theorem eventually_inversion_mass_pos (hr : Regime s M) (hc : CountWindow s true)
    (hd : HeadRoom s true) :
    ∃ c > 0, ∀ᶠ t in atTop, c ≤ (∫ v, (s t).inversionKernel true v).re := by
  by_contra! hf
  have hg (n : ℕ) : ∃ᶠ t in atTop, (∫ v, (s t).inversionKernel true v).re < 1/((n:ℝ)+1) :=
    by simpa only [not_not] using (not_eventually.mp (hf (1/((n:ℝ)+1)) (by positivity)))
  obtain ⟨φ,hφ,hφ'⟩ := extraction_forall_of_frequently hg
  obtain ⟨ψ,hψ,c,hc',hlim⟩ := inversion_subsequence (hr.comp hφ) (hc.comp hφ)
    (fun h => hφ.tendsto_atTop.eventually (hd h)) (fun h => Bool.noConfusion h)
  have hlow := (Complex.continuous_re.tendsto _).comp hlim
  rw [Complex.ofReal_re] at hlow
  have hupper : Tendsto (fun n : ℕ => 1/((ψ n:ℝ)+1)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop)).inv_tendsto_atTop
  obtain ⟨n,hn,hn'⟩ := ((hlow.eventually (lt_mem_nhds (half_lt_self hc'))).and
    (hupper.eventually (gt_mem_nhds (half_pos hc')))).exists
  exact lt_asymm hn ((hφ' (ψ n)).trans hn')

end
end Foulkes.FixedScale.Transition.ActiveLocal
