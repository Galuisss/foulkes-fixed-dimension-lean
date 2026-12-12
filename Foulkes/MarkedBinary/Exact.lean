import Foulkes.MarkedBinary.WronskianVanishing
import Foulkes.MarkedBinary.RootSyzygy
import Foulkes.MarkedBinary.RootRigidityReduction
import Foulkes.MarkedBinary.PairMarkerDetection
import Foulkes.Highest.MarkedExactBounds

namespace Foulkes.MarkedBinary

theorem cubic_root_difference_rigidity : CubicRootDifferenceRigidity :=
  cubic_rigidity_of_syzygy universalWronskianSyzygyBound

theorem joint_marker_wronskian : JointMarkerWronskianInjective :=
  jointMarkerWronskianInjective_of_cubic_rigidity cubic_root_difference_rigidity

theorem all_marker_detection (q a b : ℕ) (h : a+q ≤ b) : SquarefreeDetection q a b :=
  all_marker_detection_of_wronskian joint_marker_wronskian q a b h

end Foulkes.MarkedBinary

namespace OAI.Problem346.FiniteCharacter.Highest
open Foulkes.MarkedBinary

/-- The degree gap covers every box outside the first two rows. -/
theorem schur_order_of_tail_le_gap {r a b : ℕ} (l : Fin (r+2) → ℕ)
    (hl : Antitone l) (hs : ∑ i, l i = a*b) (hb : a + markedCount l ≤ b) :
    schurMultiplicity a b l ≤ schurMultiplicity b a l :=
  schur_order_of_two_marker_base l hl hs hb (all_marker_detection 2)

end OAI.Problem346.FiniteCharacter.Highest

namespace Foulkes.FixedScale
open Foulkes.MarkedBinary

theorem exact_bounds (r : ℕ) : Configuration.ExactBounds r :=
  ⟨fun x _ _ _ _ => x.marked_comparison_of_two_marker (all_marker_detection 2)⟩

end Foulkes.FixedScale
