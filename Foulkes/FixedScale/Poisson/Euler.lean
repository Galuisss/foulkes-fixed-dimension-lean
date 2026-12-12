import Foulkes.FixedScale.Poisson.Positive
import Foulkes.FixedScale.Diagonal.Comparison

namespace Foulkes.FixedScale
open Real Filter Topology LargeBox Diagonal
noncomputable section

variable {r : ℕ}

/-- The two finite saddle integrals have the same positive leading constant
along a further subsequence, including every bounded tail. -/
theorem diagonal_limit (r : ℕ) : Color.DiagonalLimit r := by
  intro C ε hC hε s ha _ hb hm hk hratio
  obtain ⟨hpf,hq⟩ := color_comparison hC hε ha hb hm hk hratio
  obtain ⟨A,T,Θ,δ,_,hh⟩ := eventually_controls hC hε ha hb hm hk
  have hz : ∀ᶠ t in atTop, (src (s t)).Regular A ∧ (tgt (s t)).Regular A :=
    hh.mono fun _ ht => ⟨ht.1.regular,ht.2.regular⟩
  apply tendsto_def.mpr
  intro S hS
  apply eventually_of_subseq
  intro φ hφ
  have ht := hφ.tendsto_atTop
  obtain ⟨ψ,hψ,hr,B,L,hp,q,hsrc⟩ := profile_form_subsequence (s:=s ∘ φ)
    (fun t => src (s (φ t))) (ht.eventually (hz.mono fun _ he => he.1))
  let w := s ∘ φ ∘ ψ
  have hu := (hφ.comp hψ).tendsto_atTop
  have h₁ (v) : Tendsto (fun t => (src (w t)).halfForm v) atTop (𝓝 (q v)) := hsrc v
  have h₂ (v) : Tendsto (fun t => (tgt (w t)).halfForm v) atTop (𝓝 (q v)) := by
    have he : Tendsto (fun t => (src (w t)).halfForm v - (tgt (w t)).halfForm v)
        atTop (𝓝 0) := (hq v).comp hu
    simpa only [sub_sub_cancel,sub_zero] using (h₁ v).sub he
  obtain ⟨hc,hl⟩ := hp.real_limit (Z:=fun t => src (w t)) (ha.comp hu) hC.le
    (hu.eventually hb) (hu.eventually (hz.mono fun _ he => he.1)) hr h₁
  have htgt := (hp.real_limit (Z:=fun t => tgt (w t)) (ha.comp hu) hC.le
    (hu.eventually hb) (hu.eventually (hz.mono fun _ he => he.2)) hr h₂).2
  have H := log_mass_of_fullMass (s:=w) hc (hu.eventually hz) (hpf.comp hu) hl htgt
  exact ⟨ψ,hψ,H.eventually hS⟩

theorem euler_bounds (r : ℕ) : EulerBounds r := ⟨bounded_limit r,diagonal_limit r⟩

end
end Foulkes.FixedScale
