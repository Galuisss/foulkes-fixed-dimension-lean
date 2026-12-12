import Foulkes.FixedScale.Shift
import Foulkes.FixedScale.Spatial.LocalLimit

namespace Foulkes.FixedScale.ShiftSparse

open Filter Topology Real
open Spatial

/-- The joint local coefficient estimate at an integer spatial load and a
nearby integer count. The exponent uses the actual finite part set. -/
def LocalCountInput (r : ℕ) : Prop :=
  ∀ (x : ℕ → Configuration r) (ρ : ℕ → Fin (r+2) → ℕ) (s : ℕ → Sample r) (M : ℝ),
    (∀ᶠ t in atTop, (s t).d = (x t).a ∧ (s t).L = Foulkes.Finite.youngShifted (ρ t)) →
    Tendsto (fun t => (x t).a) atTop atTop →
    Regime s M → CountWindow s true →
    Tendsto (fun t => width (s t).z.v 0 * log ((s t).d:ℝ) / ((s t).d:ℝ)) atTop (𝓝 0) →
    (∀ᶠ t in atTop, (s t).w 0 ≤ ((s t).d:ℝ)^2) →
    ∃ C : ℝ, ∀ᶠ t in atTop,
      exp (objective (parts (r+2) (s t).d 2) (s t).u (s t).w (s t).z.v -
        (s t).u * (s t).n - C * log (x t).a) ≤ Parts.layer (x t) (s t).n (ρ t)

end Foulkes.FixedScale.ShiftSparse
