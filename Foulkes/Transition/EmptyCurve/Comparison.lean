import Foulkes.Transition.EmptyCurve.Selection
import Foulkes.Transition.EmptyCurve.Bounds
import Foulkes.Transition.Assembly.Active

namespace Foulkes.FixedScale.Transition.EmptyCurve

open Real Filter Topology Set Spatial
open scoped Topology
noncomputable section

/-- The normalized actual spatial integral has a positive subsequential
limit along arbitrary choices of the mixing parameter. -/
def IntegralInput (r : ℕ) : Prop :=
  ∀ (q : CaseSequence r) (z : ℕ → Sample r) (κ ε : ℝ)
      (w : ℕ → ℝ → Fin (r+2) → ℝ) (s : ℕ → ℝ → ℝ),
    Assembly.RangeData q → Assembly.Empty q → RealPath q z κ ε w s →
    ∀ θ : ℕ → ℝ, (∀ n, θ n ∈ Icc (0:ℝ) 1) →
      ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∃ c > (0:ℝ),
        Tendsto (fun n => actualIntegral (q (φ n)) (cutoff (q (φ n)) κ) (z (φ n))
          (w (φ n) (θ (φ n))) (s (φ n) (θ (φ n))) (θ (φ n))) atTop (𝓝 c)

theorem RealPath.actualIntegralBound_of_input {r : ℕ} {q : CaseSequence r} {z : ℕ → Sample r}
    {κ ε : ℝ} {w : ℕ → ℝ → Fin (r+2) → ℝ} {s : ℕ → ℝ → ℝ}
    (h : RealPath q z κ ε w s) (hr : Assembly.RangeData q) (he : Assembly.Empty q)
    (hi : IntegralInput r) : ActualIntegralBound q (fun n => cutoff (q n) κ) z w s := by
  apply actualIntegralBound_of_subseq
  intro φ hφ θ hθ
  exact hi (q ∘ φ) (z ∘ φ) κ ε (w ∘ φ) (s ∘ φ)
    (hr.comp hφ.tendsto_atTop) (he.comp hφ.tendsto_atTop) (h.comp hφ.tendsto_atTop) θ hθ

/-- The empty range has the exact count certificates once the normalized
spatial integral has positive mass. -/
theorem eventually_emptyCount_of_integral {r : ℕ} (q : CaseSequence r)
    (hr : Assembly.RangeData q) (he : Assembly.Empty q) (hi : IntegralInput r) :
    ∀ᶠ n in atTop, Nonempty (EmptyCount (q n)) := by
  obtain ⟨N,z,hz⟩ := exists_emptyReferenceSamples_tail q hr
  let φ (n : ℕ) := n+N
  have hφ : StrictMono φ := fun _ _ h => Nat.add_lt_add_right h _
  have hr' : Assembly.RangeData (q ∘ φ) := hr.comp hφ.tendsto_atTop
  have he' : Assembly.Empty (q ∘ φ) := he.comp hφ.tendsto_atTop
  obtain ⟨κ,ε,w,s,h⟩ := exists_realPath hr' he' hz
  have hc := h.eventually_emptyCount hr' (h.actualIntegralBound_of_input hr' he' hi)
  obtain ⟨K,hK⟩ := eventually_atTop.mp hc
  refine eventually_atTop.mpr ⟨K+N,fun n hn => ?_⟩
  have hsub : K ≤ n-N := by omega
  simpa only [Function.comp_apply,φ,Nat.sub_add_cancel (show N ≤ n by omega)] using hK (n-N) hsub

theorem emptyComparison_of_integral {r : ℕ} (hi : IntegralInput r) : Assembly.EmptyComparison r := by
  intro q hr he
  exact (eventually_emptyCount_of_integral q hr he hi).mono fun _ hc => hc.some.strict

end
end Foulkes.FixedScale.Transition.EmptyCurve
