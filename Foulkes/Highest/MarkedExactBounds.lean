import Foulkes.FixedComparison
import Foulkes.Highest.MarkedSeparated

namespace Foulkes.FixedScale.Configuration

open OAI.Problem346.FiniteCharacter.Highest Foulkes.MarkedBinary

/-- The marked branch of the exact comparison for a fixed-dimensional configuration. -/
theorem marked_comparison_of_two_marker {r : ℕ} (x : Configuration r)
    (two : ∀ n d, n + 2 ≤ d → SquarefreeDetection 2 n d)
    (h : x.k = 1 ∨ x.a + x.tail ≤ x.b) : x.sourceMultiplicity ≤ x.targetMultiplicity := by
  apply Int.cast_le.mpr
  rcases h with hk | hdepth
  · have he : x.rows ((0 : Fin (r + 1)).succ.succ) = 1 := by exact_mod_cast hk
    have htail (i : Fin (r + 1)) : x.rows i.succ.succ ≤ 1 :=
      (x.sorted (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr (Fin.zero_le i)))).trans_eq he
    exact schur_order_of_single_column_tail x.rows x.sorted x.size htail x.a_le_b
  · exact schur_order_of_two_marker_base x.rows x.sorted x.size hdepth two

end Foulkes.FixedScale.Configuration
