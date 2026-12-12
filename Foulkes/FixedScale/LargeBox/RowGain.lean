import Foulkes.FixedScale.Walls.Growing

namespace Foulkes.FixedScale.LargeBox
open Real Filter Topology Foulkes.FixedScale.Configuration
noncomputable section
variable {r : ℕ} {s : CaseSequence r} {A C : ℝ}

theorem row_pair (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hC : 1 < C) (hb : ∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a)
    (h : ∀ᶠ t in atTop, (src (s t)).Regular A ∧ (tgt (s t)).Regular A)
    (hl : ∀ i, Tendsto (fun t => ((s t).rows i:ℝ)) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (AbsoluteExpansion
      (fun t => (src (s (φ t))).mass) (fun t => (tgt (s (φ t))).mass) 0 0) := by
  have hg := all_growing (s:=s) (fun t => src (s t)) ha hl
  have h₀ := h.mono fun _ ht => ht.1
  obtain ⟨φ,hφ,c,hc,h₁⟩ := hg.positive h₀ ha hC.le hb
  have ht := hφ.tendsto_atTop
  have hk := all_growing (s:=s) (fun t => tgt (s t)) ha hl
  have h₂ := h.mono fun _ ht => ht.2
  let Y := fun t => tgt (s (φ t))
  have hgy : Growing (s:=s ∘ φ) Y := fun i => (hk i).comp ht
  have hle : ∀ᶠ t in atTop, ((s (φ t)).a:ℝ) ≤ C*(s (φ t)).b :=
    Eventually.of_forall fun t =>
      (show ((s (φ t)).a:ℝ) ≤ (s (φ t)).b by exact_mod_cast (s (φ t)).a_le_b).trans
        (le_mul_of_one_le_left (by positivity) hC.le)
  obtain ⟨ψ,hψ,d,hd,h₃⟩ := hgy.positive (ht.eventually h₂) (ha.comp ht) hC.le hle
  have hu := (hφ.comp hψ).tendsto_atTop
  obtain ⟨τ,hτ,hp⟩ := combine (s:=s ∘ φ ∘ ψ) hC (hu.eventually hb) (hu.eventually h)
    hc hd (h₁.comp hψ.tendsto_atTop) h₃
  exact ⟨φ ∘ ψ ∘ τ,hφ.comp (hψ.comp hτ),hp⟩

theorem large_regular (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hC : 1 < C) (hb : ∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a)
    (hw : Tendsto (fun t => (s t).volumeRatio) atTop atTop) :
    ∀ᶠ t in atTop, (src (s t)).Regular (Saddle.largeScale r C) ∧
      (tgt (s t)).Regular (Saddle.largeScale r C) := by
  filter_upwards [ha.eventually (eventually_ge_atTop (r+3)),hb,
    hw.eventually (eventually_ge_atTop 2),
    hw.eventually (eventually_ge_atTop (exp (Saddle.gaugeBound r C+1)))] with t h₁ h₂ h₃ h₄
  exact ⟨(src _).regular_large hC h₁ (le_mul_of_one_le_left (s t).a_pos.le hC.le) h₃ h₄,
    (tgt _).regular_large hC h₁ h₂ h₃ h₄⟩

/-- Quantitative gain whenever every row tends to infinity. -/
theorem row_gain (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hC : 1 < C) (hb : ∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a)
    (hlt : ∀ᶠ t in atTop, (s t).a < (s t).b)
    (hw : Tendsto (fun t => (s t).volumeRatio) atTop atTop)
    (hl : ∀ i, Tendsto (fun t => ((s t).rows i:ℝ)) atTop atTop) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ t in atTop,
      0 < (s t).sourceMultiplicity ∧ 0 < (s t).targetMultiplicity ∧
      logGainError sourceMultiplicity targetMultiplicity (s t) ≤ K := by
  have hr := large_regular ha hC hb hw
  have hsub (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
        0 < (s (φ (ψ n))).sourceMultiplicity ∧ 0 < (s (φ (ψ n))).targetMultiplicity ∧
        logGainError sourceMultiplicity targetMultiplicity (s (φ (ψ n))) ≤ K := by
    have ht := hφ.tendsto_atTop
    obtain ⟨ψ,hψ,⟨p⟩⟩ := row_pair (s:=s ∘ φ) (ha.comp ht) hC (ht.eventually hb)
      (ht.eventually hr) (fun i => (hl i).comp ht)
    have hu := (hφ.comp hψ).tendsto_atTop
    obtain ⟨e⟩ := expansion_of_integral (s:=s ∘ φ ∘ ψ) hC (ha.comp hu) (hu.eventually hb) (hw.comp hu) p
    obtain ⟨b⟩ := e.to_large (hw.comp hu)
    exact ⟨ψ,hψ,b.eventually_bounded_error (hu.eventually hlt)⟩
  have hpos : ∀ᶠ t in atTop, 0 < (s t).sourceMultiplicity ∧ 0 < (s t).targetMultiplicity :=
    eventually_of_subseq fun φ hφ => by
      obtain ⟨ψ,hψ,_,_,hp⟩ := hsub φ hφ
      exact ⟨ψ,hψ,hp.mono fun _ ht => ⟨ht.1,ht.2.1⟩⟩
  obtain ⟨K,hK,hb'⟩ := eventually_bounded_of_subseq
    (f:=fun t => logGainError sourceMultiplicity targetMultiplicity (s t)) fun φ hφ => by
      obtain ⟨ψ,hψ,k,hk,hp⟩ := hsub φ hφ
      exact ⟨ψ,hψ,k,hk,hp.mono fun _ ht => ht.2.2⟩
  exact ⟨K,hK,(hpos.and hb').mono fun _ ht => ⟨ht.1.1,ht.1.2,ht.2⟩⟩

end
end Foulkes.FixedScale.LargeBox
