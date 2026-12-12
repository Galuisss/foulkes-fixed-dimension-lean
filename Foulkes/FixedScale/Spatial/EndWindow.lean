import Foulkes.FixedScale.Spatial.EndTensor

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

theorem mem_window {v : Phases r} :
    v ∈ window (offset B) (labels L) ↔ ∀ i ∈ B, |v i.succ| ≤ π*√((L i:ℝ)+1) := by
  simp only [window,Set.mem_ofPred_eq,offset,forall_mem_map,emb_succ,label_succ]

theorem Profile.phase_window (h : Profile s B L) (hr : Regime s M) (joint : Bool) (v : Phases r)
    (i : Fin (r+2)) (hv : |v i.succ| ≠ π*√((L i:ℝ)+1)) :
    ∀ᶠ t in atTop, (s t).phi joint v i ∈ Set.Ioc (-π) π ↔
      (i ∈ B → |v i.succ| ≤ π*√((L i:ℝ)+1)) := by
  by_cases hi : i ∈ B
  · have ht := (h.phi_limit joint hr v hi).abs
    have hp : 0 < √((L i:ℝ)+1) := by positivity
    rw [tailPhase,abs_div,abs_of_pos hp] at ht
    rcases lt_or_gt_of_ne hv with hh|hh
    · filter_upwards [ht.eventually (gt_mem_nhds ((div_lt_iff₀ hp).mpr hh))] with t ht
      exact iff_of_true ⟨(abs_lt.mp ht).1,(abs_lt.mp ht).2.le⟩ (fun _ => hh.le)
    filter_upwards [ht.eventually (lt_mem_nhds ((lt_div_iff₀ hp).mpr hh))] with t ht
    exact iff_of_false (fun he => ht.not_ge (abs_le.mpr ⟨he.1.le,he.2⟩)) (fun he => hh.not_ge (he hi))
  filter_upwards [(h.phi_zero joint hr v hi).eventually
    (Ioc_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos)] with t ht
  exact iff_of_true ht (fun hi' => (hi hi').elim)

theorem Profile.in_window (h : Profile s B L) (hr : Regime s M) (joint : Bool) (v : Phases r)
    (hv : ∀ i, |v i| ≠ π*√((labels L i:ℝ)+1)) :
    ∀ᶠ t in atTop, v ∈ (s t).inversionDomain joint ↔ v ∈ window (offset B) (labels L) := by
  have ht := eventually_all.mpr fun i =>
    h.phase_window hr joint v i (by simpa only [label_succ] using hv i.succ)
  filter_upwards [ht,(hr.psi_zero joint v).eventually
    (Ioc_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos)] with t ht hu
  rw [mem_window]
  exact ⟨fun he i => (ht i).mp (he.2 i (Set.mem_univ _)),fun he =>
    ⟨hu,fun i _ => (ht i).mpr (he i)⟩⟩

theorem Profile.principal_limit (h : Profile s B L) (hr : Regime s M)
    (hc : CountWindow s joint) {q : Phases r → ℝ}
    (hq : ∀ v, Tendsto (fun t => (s t).z.halfForm joint v) atTop (𝓝 (q v))) :
    ∀ᵐ v, Tendsto (fun t => (s t).principal joint B v) atTop (𝓝 (model joint B L q v)) := by
  filter_upwards [LargeBox.outside_boundary (labels L)] with v hv
  rw [model,poissonWeyl,poissonTensor,LargeBox.poisson_product_rows,product_pairs]
  by_cases he : v ∈ window (offset B) (labels L)
  · rw [Set.indicator_of_mem he,limitKernel]
    have hh := (((h.exponential_limit hr hc v (hq _)).mul
      (h.tail_product_limit hr joint v)).mul (h.singletons_limit hr joint v)).mul_const
        (padding joint v:ℂ)
    rw [mul_one] at hh
    convert hh.congr' (f₂:=fun t => (s t).principal joint B v) ?_ using 2
    · ring
    filter_upwards [h.in_window hr joint v hv] with t ht
    rw [Sample.principal,Set.indicator_of_mem (ht.mpr he),principalIntegrand];ring
  rw [Set.indicator_of_notMem he,zero_mul,mul_zero]
  apply tendsto_const_nhds.congr'
  filter_upwards [h.in_window hr joint v hv] with t ht
  rw [Sample.principal,Set.indicator_of_notMem (mt ht.mp he)]

end
end Foulkes.FixedScale.Spatial
