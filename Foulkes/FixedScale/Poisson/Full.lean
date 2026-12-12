import Foulkes.FixedScale.Poisson.Tensor

namespace Foulkes.FixedScale.LargeBox
open Finset Real Filter Topology Saddle MeasureTheory
open scoped Classical
noncomputable section
variable {r : ℕ} {s : CaseSequence r} {B : Finset (Fin (r+3))} {L : Fin (r+3) → ℕ}
    {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)} {A C : ℝ}

theorem comparable_degrees (Z : ∀ t, Saddle (s t) (N t) (D t))
    (hC : 1 ≤ C) (hb : ∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a) :
    ∀ᶠ t in atTop, (D t:ℝ) ≤ C*N t := by
  filter_upwards [hb] with t ht
  have h₁ : D t ≤ (s t).b := Nat.le_of_mul_le_mul_left (by
    rw [← (Z t).mult]
    exact Nat.mul_le_mul_right _ (Z t).hn)
    (by have := (s t).a_ge_two; omega)
  exact (Nat.cast_le.mpr h₁).trans (ht.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Z t).hn) (zero_le_one.trans hC)))

/-- Local limit of the full Euler-Weyl integral, including repeated rows
at arbitrary scales and a fixed bounded tail. -/
theorem TailProfile.full_limit (h : TailProfile s B L)
    (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hC : 1 ≤ C) (hb : ∀ᶠ t in atTop, ((s t).b:ℝ) ≤ C*(s t).a)
    (hz : ∀ᶠ t in atTop, (Z t).Regular A) (hr : RowLimits s)
    {q : Phases r → ℝ} (hq : ∀ v, Tendsto (fun t => (Z t).halfForm v) atTop (𝓝 (q v))) :
    Integrable (poissonProduct B L q) ∧ Tendsto (fun t => (Z t).fullMass)
      atTop (𝓝 (∫ v, poissonProduct B L q v)) := by
  obtain ⟨hi,hl⟩ := h.product_limit ha hz hr hq
  have he := principal_reduction hz ha hC (comparable_degrees Z hC hb) hr
    (h.scales Z ha) (h.fixes ha)
  exact ⟨hi,by simpa only [sub_add_cancel,zero_add] using he.add hl⟩

theorem profile_form_subsequence (Z : ∀ t, Saddle (s t) (N t) (D t))
    (hz : ∀ᶠ t in atTop, (Z t).Regular A) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ RowLimits (s ∘ φ) ∧
      ∃ B L, TailProfile (s ∘ φ) B L ∧
       ∃ q : Phases r → ℝ, ∀ v, Tendsto (fun t => (Z (φ t)).halfForm v) atTop (𝓝 (q v)) := by
  obtain ⟨φ,hφ,M,_,hM⟩ := form_subsequence Z hz
  obtain ⟨ψ,hψ,B,L,hp⟩ := profile_subsequence (s ∘ φ)
  obtain ⟨τ,hτ,hr⟩ := row_subsequence (s ∘ φ ∘ ψ)
  exact ⟨φ ∘ ψ ∘ τ,hφ.comp (hψ.comp hτ),hr,B,L,hp.comp hτ,fun v => M v v,
    fun v => (hM v).comp (hψ.comp hτ).tendsto_atTop⟩

end
end Foulkes.FixedScale.LargeBox
