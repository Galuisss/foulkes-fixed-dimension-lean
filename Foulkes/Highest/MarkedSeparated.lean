import Foulkes.Highest.MarkedComparison
import Foulkes.MarkedBinary.OneMarker

namespace OAI.Problem346.FiniteCharacter.Highest

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.MarkedBinary

noncomputable section

private theorem separated_marker_detection_of_weights {q a b : ℕ} (hab : a ≤ b)
    (J : Finset (Fin q)) (F : Equation q) (hom : F.IsHomogeneous a)
    (formDegree : ∀ d ∈ F.vars, d.degree = b)
    (marked : ∀ j, F.IsWeightedHomogeneous (coefficientMarkerWeight j) (if j ∈ J then 1 else 0))
    (separated : ∀ d ∈ F.vars, ∀ j k : Fin q, j ≠ k → d (.inr j) = 0 ∨ d (.inr k) = 0)
    (split : aeval (formalCoefficients b q) F = 0) : F = 0 := by
  induction a generalizing J F with
  | zero => exact constant_equation_zero F hom split
  | succ a ih =>
    by_cases hJ : J.Nonempty
    · obtain ⟨h,hh⟩ := hJ
      have hmark : F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1 := by
        simpa only [hh, ite_true] using marked h
      apply equation_zero_of_marked_partials h F hmark
      intro d hd hdpos
      have hd1 : d (.inr h) = 1 := by
        have hle := exponent_squarefree_at F hmark d hd
        omega
      have hsep (u : FormIndex q) (hu : u ∈ F.vars) (hu1 : u (.inr h) = 1)
          (j : Fin q) (hj : j ≠ h) : u (.inr j) = 0 :=
        (separated u hu h j hj.symm).resolve_left (by simp [hu1])
      have hzero := separated_marker_derivative_split_zero (by omega) F h formDegree hmark hsep split d hd hdpos
      apply ih (by omega) (J.erase h) (pderiv d F) hom.pderiv
        (fun u hu => formDegree u (vars_pderiv_subset F d hu)) _
        (fun u hu => separated u (vars_pderiv_subset F d hu)) hzero
      intro j
      apply (marked j).pderiv (i := d)
      by_cases hj : j = h
      · subst j
        simp [coefficientMarkerWeight, hh, hd1]
      · have hzero := hsep d hd hd1 j hj
        simp [coefficientMarkerWeight, hj, hzero]
    · have he : J = ∅ := not_nonempty_iff_eq_empty.mp hJ
      subst J
      exact markerDetection_of_active_alphabet ∅ (by
        simpa only [card_empty] using zero_marker_detection (a + 1) b hab) F hom formDegree marked split

/-- Equations separated by marker are detected by split forms throughout the Foulkes range. -/
theorem separated_marker_detection (q a b : ℕ) (hab : a ≤ b) : SeparatedMarkerDetection q a b := by
  intro F hom hdegree hmark hsep hzero
  exact separated_marker_detection_of_weights hab (univ : Finset (Fin q)) F hom hdegree
    (fun j : Fin q => by simpa only [mem_univ, ite_true] using hmark j) hsep hzero

/-- The single-column branch of the exact binary reduction. -/
theorem schur_order_of_single_column_tail {r a b : ℕ} (l : Fin (r + 2) → ℕ)
    (hl : Antitone l) (hs : ∑ i, l i = a * b) (htail : ∀ i : Fin r, l i.succ.succ ≤ 1)
    (hab : a ≤ b) : schurMultiplicity a b l ≤ schurMultiplicity b a l :=
  schur_order_of_separatedMarkers l hl hs htail (separated_marker_detection _ a b hab)

/-- For the depth branch of the exact reduction, only the two-marker base
case of Chow detection is needed. -/
theorem schur_order_of_two_marker_base {r a b : ℕ} (l : Fin (r + 2) → ℕ)
    (hl : Antitone l) (hs : ∑ i, l i = a * b) (hb : a + markedCount l ≤ b)
    (two : ∀ n d, n + 2 ≤ d → SquarefreeDetection 2 n d) :
    schurMultiplicity a b l ≤ schurMultiplicity b a l := by
  apply schur_order_of_marker_base l hl hs hb
  intro q hq n d hnd
  interval_cases q
  · exact zero_marker_detection n d (by omega)
  · exact one_marker_detection n d hnd
  · exact two n d hnd

end
end OAI.Problem346.FiniteCharacter.Highest
