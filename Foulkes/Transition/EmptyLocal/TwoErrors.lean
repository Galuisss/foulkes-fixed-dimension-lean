import Foulkes.Transition.EmptyLocal.Comparison

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Real Filter Topology MeasureTheory Spatial Spatial.Sample Walls
open LargeBox (Phases window atomPhase)
open scoped Classical
noncomputable section

variable {r : ℕ}

theorem wallCost_eq_div {δ : ℝ} (hδ : 0 < δ) :
    wallCost r δ = wallCost r 1 / δ^wallDegree r := by
  have he : 2/radius r δ = (2/radius r 1)/δ := by
    unfold radius
    field_simp [hδ.ne']
  unfold wallCost
  rw [he,div_pow,div_mul_eq_mul_div]

/-- The Weyl angle replacement uses a fixed disk. The Taylor correction can
use a smaller disk provided its error still tends to zero after division. -/
theorem integral_limit_of_two_errors {s : ℕ → Sample r} {ν : ℕ → Fin (r+2) → ℝ}
    {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ} {M : ℝ} (h : Profile s B L) (hr : Regime s M)
    (hNear : ∀ i, Tendsto (fun t => exp (ν t i-(s t).z.v i)) atTop (𝓝 1))
    (hν : ∀ᶠ t in atTop, StrictAnti (ν t) ∧ ∀ i, ν t i < 0)
    (hSlack : ∀ᶠ t in atTop, ∀ i, slack (s t).z.v i ≤ 2*slack (ν t) i)
    (A primary center full : ℕ → Phases r → ℂ) (q : Phases r → ℝ)
    (hm : ∀ t, Measurable (A t))
    (hp : ∀ᶠ t in atTop, Integrable (primary t)) (hc : ∀ᶠ t in atTop, Integrable (center t))
    (hf : ∀ᶠ t in atTop, Integrable (full t))
    (hA : ∀ᵐ v, v ∈ window (offset B) (labels L) →
      Tendsto (fun t => A t v) atTop
        (𝓝 ((exp (-q (cut B v)):ℂ)* ∏ i ∈ offset B, Complex.exp (atomPhase (labels L) v i))))
    (hEnvelope : ∃ D ≥ 0, ∀ᶠ t in atTop, ∀ v ∈ (s t).inversionDomain false,
      ‖A t v‖ * Sample.padding false v ≤ D/(1+‖v‖^2)^((r+3)+(r+2)))
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁' : δ₁ ≤ 1) (ε₁ : ℕ → ℝ) (hε₁ : Tendsto ε₁ atTop (𝓝 0))
    (hWalls₁ : ∀ᶠ t in atTop, 0 ≤ ε₁ t ∧
      Nonempty (WallControlAt (s t) (ν t) (primary t - principalKernelAt (s t) (ν t) B (A t)) δ₁ (ε₁ t)))
    (δ₂ ε₂ : ℕ → ℝ) (hε₂ : Tendsto (fun t => ε₂ t / δ₂ t^wallDegree r) atTop (𝓝 0))
    (hWalls₂ : ∀ᶠ t in atTop, 0 < δ₂ t ∧ δ₂ t ≤ 1 ∧ 0 ≤ ε₂ t ∧
      Nonempty (WallControlAt (s t) (ν t) (center t - primary t) (δ₂ t) (ε₂ t)))
    (hOuter : Tendsto (fun t => ∫ v, full t v - center t v) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun t => ∫ v, full t v) atTop (𝓝 (c:ℂ)) := by
  obtain ⟨hi,c,hc₀,ht⟩ := integral_principalAt_limit h hr hNear hν hSlack A q hm hA hEnvelope
  have h₁ : Tendsto (fun t => ∫ v, primary t v - principalKernelAt (s t) (ν t) B (A t) v)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [zero_mul] using hε₁.mul_const (wallCost r δ₁))
    filter_upwards [hp,hi,hWalls₁,hν] with t hp hi hw hn
    obtain ⟨hε,⟨W⟩⟩ := hw
    exact W.integral_le hn.1 (hp.sub hi) hδ₁ hδ₁' hε
  have h₂ : Tendsto (fun t => ∫ v, center t v - primary t v) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [zero_mul] using hε₂.mul_const (wallCost r 1))
    filter_upwards [hc,hp,hWalls₂,hν] with t hC hP hw hn
    obtain ⟨hδ,hδ',hε,⟨W⟩⟩ := hw
    refine (W.integral_le hn.1 (hC.sub hP) hδ hδ' hε).trans_eq ?_
    rw [wallCost_eq_div hδ]
    ring
  refine ⟨c,hc₀,?_⟩
  have hh := hOuter.add (h₂.add (h₁.add ht))
  simp only [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [hp,hc,hf,hi] with t hp hc hf hi
  rw [integral_sub hf hc,integral_sub hc hp,integral_sub hp hi,sub_add_cancel,sub_add_cancel,sub_add_cancel]

end
end Foulkes.FixedScale.Transition.EmptyLocal
