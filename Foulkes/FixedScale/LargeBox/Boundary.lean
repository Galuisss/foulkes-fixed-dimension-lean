import Foulkes.FixedScale.LargeBox.RowGain

namespace Foulkes.FixedScale.LargeBox
open Filter Topology Real
noncomputable section
variable {r : ℕ} {s : CaseSequence r} {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)}
  {A C : ℝ}

def BoundedRow (s : CaseSequence r) : Prop :=
  ∃ i B, ∀ t, ((s t).rows i:ℝ) ≤ B

def PositiveSubsequence (Z : ∀ t, Saddle (s t) (N t) (D t)) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℝ, 0 < c ∧
    Tendsto (fun t => (Z (φ t)).fullMass.re) atTop (𝓝 c)

/-- A single saddle order, restricted to sequences with a bounded row. -/
def BoundaryLimit (r : ℕ) : Prop :=
  ∀ C A : ℝ, 1 < C → ∀ (s : CaseSequence r) (N D : ℕ → ℕ)
    (Z : ∀ t, Saddle (s t) (N t) (D t)),
    Tendsto (fun t => (s t).a) atTop atTop →
    (∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a) →
    (∀ᶠ t in atTop, (Z t).Regular A) → BoundedRow s → PositiveSubsequence Z

theorem restrict_positive {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (p : PositiveSubsequence (s:=s ∘ φ) (N:=N ∘ φ) (D:=D ∘ φ) (fun t => Z (φ t))) :
    PositiveSubsequence Z := by
  obtain ⟨ψ,hψ,c,hc,ht⟩ := p
  exact ⟨φ ∘ ψ,hφ.comp hψ,c,hc,ht⟩

theorem positive_of_boundary (hlim : BoundaryLimit r)
    (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hC : 1 < C) (hb : ∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a)
    (h : ∀ᶠ t in atTop, (Z t).Regular A) : PositiveSubsequence Z := by
  have reduce (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (he : BoundedRow (s ∘ φ)) :
      PositiveSubsequence Z :=
    restrict_positive hφ (hlim C A hC _ _ _ _ (ha.comp hφ.tendsto_atTop)
      (hφ.tendsto_atTop.eventually hb) (hφ.tendsto_atTop.eventually h) he)
  by_cases hr : ∀ i, Tendsto (fun t => ((s t).rows i:ℝ)) atTop atTop
  · have hg := all_growing Z ha hr
    have hd : ∀ᶠ t in atTop, (D t:ℝ) ≤ C*N t := by
      filter_upwards [hb] with t ht
      have h₁ : D t ≤ (s t).b := Nat.le_of_mul_le_mul_left (by
        rw [← (Z t).mult]
        exact Nat.mul_le_mul_right _ (Z t).hn)
        (by have := (s t).a_ge_two; omega)
      exact (Nat.cast_le.mpr h₁).trans (ht.trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Z t).hn) (zero_le_one.trans hC.le)))
    exact hg.positive h ha hC.le hd
  · obtain ⟨i,hi⟩ := not_forall.mp hr
    rw [tendsto_atTop] at hi
    obtain ⟨B,hB⟩ := not_forall.mp hi
    obtain ⟨φ,hφ,hf⟩ := extraction_of_frequently_atTop (not_eventually.mp hB)
    exact reduce φ hφ ⟨i,B,fun t => (lt_of_not_ge (hf t)).le⟩

theorem joint_of_boundary (hlim : BoundaryLimit r)
    (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hC : 1 < C) (hb : ∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a)
    (h : ∀ᶠ t in atTop, (src (s t)).Regular A ∧ (tgt (s t)).Regular A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (AbsoluteExpansion
      (fun t => (src (s (φ t))).mass) (fun t => (tgt (s (φ t))).mass) 0 0) := by
  obtain ⟨φ,hφ,c,hc,h₁⟩ := positive_of_boundary (Z:=fun t => src (s t))
    hlim ha hC hb (h.mono fun _ ht => ht.1)
  have ht := hφ.tendsto_atTop
  obtain ⟨ψ,hψ,d,hd,h₂⟩ := positive_of_boundary (s:=s ∘ φ) (Z:=fun t => tgt (s (φ t)))
    hlim (ha.comp ht) hC (ht.eventually hb) (ht.eventually (h.mono fun _ hn => hn.2))
  have hu := (hφ.comp hψ).tendsto_atTop
  obtain ⟨τ,hτ,hp⟩ := combine (s:=s ∘ φ ∘ ψ) hC (hu.eventually hb) (hu.eventually h)
    hc hd (h₁.comp hψ.tendsto_atTop) h₂
  exact ⟨φ ∘ ψ ∘ τ,hφ.comp (hψ.comp hτ),hp⟩

theorem large_of_boundary (hlim : BoundaryLimit r) : IntegralLimit r := by
  intro C hC s ha _ hb hW
  exact joint_of_boundary hlim ha hC hb (large_regular ha hC hb hW)

end
end Foulkes.FixedScale.LargeBox
