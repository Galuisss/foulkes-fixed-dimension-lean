import Foulkes.Transition.EmptyEndpoints.Certificate

namespace Foulkes.FixedScale.Transition.EmptyEndpoints

open Filter Topology Real Spatial

noncomputable section

/-- Finish the exact empty-count comparison from its relative derivative
estimate and the actual stationary curves. The endpoint errors are
supplied by the finite count bounds. -/
theorem eventually_emptyCount_of_relative_derivative {r : ℕ} (q : CaseSequence r) (J : ℕ → ℕ)
    (W ref : ℕ → Fin (r+2) → ℝ) (w : ℕ → ℝ → Fin (r+2) → ℝ) (s : ℕ → ℝ → ℝ)
    (ha : Tendsto (fun t ↦ (q t).a) atTop atTop) (hn : ∀ t, (q t).Normal)
    (hLegal : ∀ᶠ t in atTop, (q t).Legal)
    (hR : UpperBound (fun t ↦ (q t).scale) (fun t ↦ (q t).a))
    (hH : UpperBound (fun t ↦ (q t).hScale) (fun t ↦ log (q t).a))
    {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ)
    (hRef : ∀ᶠ t in atTop, (∀ i, ref t i < 0) ∧ volume (ref t) ≤ C*(q t).scale ∧
      (q t).m ≤ 2*(width (ref t) 0-1)*volume (ref t))
    (hMixed : ∀ᶠ t in atTop, MixedEndpointData (q t) (J t) (W t) (ref t) (w t) (s t) κ)
    (A B P : ℕ → ℝ → ℝ) (δ : ℕ → ℝ) {E : ℝ} (hδ : ∀ᶠ t in atTop, ((q t).a:ℝ)^(-E) ≤ δ t)
    (hCut : ∀ᶠ t in atTop, J t ≤ (q t).a ∧ δ t ≤ 1)
    (hInsert : ∀ᶠ t in atTop, ∀ θ ∈ Set.Icc (0:ℝ) 1, B t θ+δ t ≤ A t θ ∧ 2*δ t ≤ P t θ)
    (hStat : ∀ᶠ t in atTop, ∀ θ ∈ Set.Icc (0:ℝ) 1,
      HasDerivAt (fun u ↦ action (q t) (W t) (w t u) (s t u) u) (-(A t θ-B t θ)) θ)
    (hError : ∀ᶠ t in atTop, ∀ θ ∈ Set.Icc (0:ℝ) 1,
      |deriv (CountCurve.curve (q t) (J t)) θ +
        P t θ*exp (action (q t) (W t) (w t θ) (s t θ) θ)*(A t θ-B t θ)| ≤
      (P t θ*exp (action (q t) (W t) (w t θ) (s t θ) θ)*(A t θ-B t θ))/2) :
    ∀ᶠ t in atTop, Nonempty (EmptyCount (q t)) := by
  have hEndpoints := endpoint_remainders_for_certificate q J W ref w s ha hn hLegal hR hH hC hκ hRef hMixed δ hδ
  filter_upwards [hEndpoints,hδ,hCut,hInsert,hStat,hError] with t he hd hc hi hs hr
  have hδ₀ : 0 < δ t := (rpow_pos_of_pos (q t).a_pos _).trans_le hd
  exact emptyCount_of_relative_derivative (q t) (J t) hc.1 (fun θ ↦ action (q t) (W t) (w t θ) (s t θ) θ)
    (A t) (B t) (P t) hδ₀ hc.2 (fun θ hθ ↦ (hi θ hθ).1) (fun θ hθ ↦ (hi θ hθ).2) hs hr he.1 he.2

end
end Foulkes.FixedScale.Transition.EmptyEndpoints
