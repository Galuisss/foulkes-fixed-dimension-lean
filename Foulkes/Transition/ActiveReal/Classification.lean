import Foulkes.Transition.ActiveReal.Window

namespace Foulkes.FixedScale.Transition.ActiveReal

open Filter Topology Real Spatial

noncomputable section

variable {r : ℕ}

def ReferenceActive (s : CaseSequence r) : Prop :=
  ∀ τ > (0:ℝ), ∀ᶠ t in atTop, ∀ z : Reference (s t),
    (1-τ)*(s t).a ≤ referenceMean (s t) z

theorem reference_active_or_empty_subseq (s : CaseSequence r) :
    ReferenceActive s ∨ ∃ τ > (0:ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ t (z : Reference (s (φ t))), referenceMean (s (φ t)) z ≤ (1-τ)*(s (φ t)).a := by
  by_cases h : ReferenceActive s
  · exact Or.inl h
  right
  unfold ReferenceActive at h
  push Not at h
  obtain ⟨τ,hτ,h⟩ := h
  obtain ⟨φ,hφ,hsub⟩ := extraction_of_frequently_atTop h
  refine ⟨τ,hτ,φ,hφ,?_⟩
  intro t z
  obtain ⟨y,hy⟩ := hsub t
  exact (y.eq z (s (φ t)).a_ge_two) ▸ hy.le

theorem eventually_reference {s : CaseSequence r}
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (hn : ∀ t, (s t).Normal)
    (hm : Tendsto (fun t => (s t).m/((s t).a:ℝ)^2) atTop (𝓝 0)) :
    ∀ᶠ t in atTop, Nonempty (Reference (s t)) := by
  filter_upwards [eventually_regular ha hn hm 0] with t h
  exact ⟨(h (s t).a le_rfl).solve ⟨by simp,le_rfl⟩⟩

theorem cap_upperBound (s : CaseSequence r) {η : ℕ → ℝ}
    (hη₀ : ∀ᶠ t in atTop, 0 ≤ η t) (hη : ∃ D > (0:ℝ), ∀ᶠ t in atTop, η t ≤ D)
    (hR : UpperBound (fun t => (s t).scale) (fun t => (s t).a)) :
    UpperBound (fun t => (cap (s t) (η t):ℝ)) (fun t => (s t).a) := by
  obtain ⟨C,hC,hR⟩ := hR
  obtain ⟨D,hD,hη⟩ := hη
  refine ⟨1+D*C,by positivity,?_⟩
  filter_upwards [hη₀,hη,hR] with t h₀ ht hR
  refine (cap_le (s t) h₀).trans ?_
  have h := mul_le_mul ht hR (s t).scale_pos.le hD.le
  linarith only [h]

theorem cap_eventually_near_a (s : CaseSequence r) {η : ℕ → ℝ}
    (hη₀ : ∀ᶠ t in atTop, 0 ≤ η t) (hη : Tendsto η atTop (𝓝 0))
    (hR : UpperBound (fun t => (s t).scale) (fun t => (s t).a)) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ t in atTop, (cap (s t) (η t):ℝ) ≤ (1+τ)*(s t).a := by
  obtain ⟨C,hC,hR⟩ := hR
  filter_upwards [hη₀,hη.eventually (gt_mem_nhds (div_pos hτ hC)),hR] with t h₀ ht hR
  refine (cap_le (s t) h₀).trans ?_
  have h := mul_le_mul ht.le hR (s t).scale_pos.le (div_nonneg hτ.le hC.le)
  have he : (τ/C)*(C*(s t).a) = τ*(s t).a := by field_simp
  linarith only [h,he]

end
end Foulkes.FixedScale.Transition.ActiveReal
