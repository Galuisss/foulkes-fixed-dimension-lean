import Foulkes.MarkedBinary.PairMarkerEquation
import Foulkes.Highest.MarkedSeparated

namespace Foulkes.MarkedBinary

open MvPolynomial

/-- Two-marker detection follows from the joint-marker Wronskian injection. -/
theorem two_marker_detection_of_wronskian (injective : JointMarkerWronskianInjective)
    (a b : ℕ) (hab : a+2 ≤ b) : SquarefreeDetection 2 a b := by
  intro F hom degree marked split
  have hsep := pair_marker_separated_of_wronskian injective hab F hom degree marked split
  apply OAI.Problem346.FiniteCharacter.Highest.separated_marker_detection 2 a b (by omega)
    F hom degree marked _ split
  intro d hd j k hj
  fin_cases j <;> fin_cases k
  · exact False.elim (hj rfl)
  · exact hsep d hd
  · exact (hsep d hd).symm
  · exact False.elim (hj rfl)

/-- The two-marker Wronskian injection gives detection in the entire binary
depth range. -/
theorem all_marker_detection_of_wronskian (injective : JointMarkerWronskianInjective)
    (q a b : ℕ) (hab : a+q ≤ b) : SquarefreeDetection q a b := by
  apply all_marker_detection_of_base _ q a b hab
  intro p hp n d hnd
  interval_cases p
  · exact zero_marker_detection n d (by omega)
  · exact one_marker_detection n d hnd
  · exact two_marker_detection_of_wronskian injective n d hnd

end Foulkes.MarkedBinary
