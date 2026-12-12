import Foulkes.FixedScale.Uncapped.Step
import Foulkes.FixedScale.Spatial.Saddle

open Filter Topology

namespace Foulkes.FixedScale.Uncapped

/-- The local saddle lower bound for the actual extra two-strip term. -/
def LocalLowerInput (r : ℕ) : Prop :=
  ∀ (s : CaseSequence r) (j : ℕ → ℕ) (η : ℕ → Fin (r+1) → ℕ)
    (z : (n : ℕ) → Spatial.Saddle (s n).tailSize (extraLoads (s n) (j n) (η n)) 0),
    Tendsto (fun n ↦ (s n).second-(j n+1)+1) atTop atTop →
    Tendsto (fun n ↦ extraLoads (s n) (j n) (η n) 0/((s n).tailSize : ℝ)^2) atTop (𝓝 0) →
    (∀ᶠ n in atTop, ((s n).tailSize : ℝ) ≤ (extraLoads (s n) (j n) (η n) 0)^2) →
    (∀ i : Fin (r+1), Tendsto (fun n ↦ extraLoads (s n) (j n) (η n) 0/
      extraLoads (s n) (j n) (η n) i.succ) atTop atTop) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      Real.exp (extraExponent (s n) (j n) (η n) (z n).v-C*Real.log (s n).tailSize) ≤
        Parts.shiftTerm (s n) ((s n).second-(j n+1)+1) (η n)

end Foulkes.FixedScale.Uncapped
