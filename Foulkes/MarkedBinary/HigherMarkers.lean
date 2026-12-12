import Foulkes.MarkedBinary.RemoveMarkers
import Foulkes.MarkedBinary.LinearEquations

namespace Foulkes.MarkedBinary

open MvPolynomial

/-- The cases with up to two marked letters imply all numbers of marked
letters in the range (bge a+q). -/
theorem all_marker_detection_of_base
    (base : ∀ q ≤ 2, ∀ a b, a+q ≤ b → SquarefreeDetection q a b)
    (q a b : ℕ) (hdepth : a+q ≤ b) : SquarefreeDetection q a b := by
  induction q using Nat.strongRecOn generalizing a b with
  | ind q ih =>
    by_cases hq : q ≤ 2
    · exact base q hq a b hdepth
    intro F hom formDegree marked split
    by_cases ha : 2 ≤ a
    · exact higher_marker_equation_zero_of_smaller ha (by omega) hdepth
        F hom formDegree marked split
        (fewerMarkerDetection_of_smaller_alphabets (fun n hn => ih n hn a (b-1) (by omega)))
        (fewerMarkerDetection_of_smaller_alphabets (fun n hn => ih n hn a b (by omega)))
        (fewerMarkerDetection_of_smaller_alphabets (fun n hn => ih n hn (a-1) b (by omega)))
    · interval_cases a
      · exact constant_equation_zero F hom split
      · exact linear_equation_zero F hom formDegree split

end Foulkes.MarkedBinary
