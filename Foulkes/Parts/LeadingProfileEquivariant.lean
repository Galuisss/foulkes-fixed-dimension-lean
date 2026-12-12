import Foulkes.Parts.LeadingColumnAction
import Foulkes.Parts.LeadingProfileAssignment
import Foulkes.Parts.ProfileLinear

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite OAI.Problem346.FiniteCharacter

noncomputable section

variable {n t d B : ℕ}

/-- Profile letters are evaluated in the head row or as centered power sums. -/
private def leadingRowAlgEval (n t B : ℕ) :
    LeadingRowSource t B →ₐ[ℂ] MvPolynomial (Fin t) (RowPolynomial ℂ n t) where
  toRingHom := leadingRowEval n t B
  commutes' := fun c => by
    change leadingRowEval n t B (C (C c)) = C (C c)
    rw [leadingRowEval, map_C]
    change C (aeval (centeredPowerSum n t B) (C c)) = _
    rw [aeval_C, algebraMap_eq]

def leadingProfileEval (n t d B : ℕ) :
    ProfilePolynomial t (leadingProfileWidths d B) →ₐ[ℂ] MvPolynomial (Fin t) (RowPolynomial ℂ n t) :=
  (leadingRowAlgEval n t B).comp (leadingProfileSpecialization d B)

@[simp] theorem leadingProfileEval_X_none (m : InnerWeights t d) :
    leadingProfileEval n t d B (X ⟨none,m⟩) = map C (monomial (stripExponent m.val) (1 : ℂ)) := by
  rw [leadingProfileEval, AlgHom.comp_apply, leadingProfileSpecialization, aeval_X]
  change leadingRowEval n t B (monomial (stripExponent m.val) 1) = _
  simp [leadingRowEval]

@[simp] theorem leadingProfileEval_X_some (j : Fin (B - 1)) (m : InnerWeights t (j.val + 2)) :
    leadingProfileEval n t d B (X ⟨some j,m⟩) =
      C (centerRows n t (rowPolarization n t (monomial (stripExponent m.val) 1))) := by
  rw [leadingProfileEval, AlgHom.comp_apply, leadingProfileSpecialization, aeval_X]
  change leadingRowEval n t B (leadingProfileLetter d B ⟨some j,m⟩) = _
  simp [leadingProfileLetter, leadingRowEval, centeredPowerSum, rowPolarization_monomial]

private theorem leadingProfileEval_C (c : ℂ) :
    leadingProfileEval n t d B (C c) = C (C c) :=
  (leadingProfileEval n t d B).commutes c

/-- The specialization of profiled words at centered rows respects column substitutions. -/
theorem leadingProfileEval_equivariant (n d B : ℕ) (A : Matrix (Fin t) (Fin t) ℂ) :
    (leadingProfileEval n t d B).comp (profileCoordinateAction (leadingProfileWidths d B) A) =
      (splitColumnAction n A).comp (leadingProfileEval n t d B) := by
  apply algHom_ext
  rintro ⟨j,m⟩
  obtain ⟨w,hw⟩ := exists_word_of_counts (leadingProfileWidths d B j) m.val (mem_piAntidiag.1 m.property).1
  have he : localExponent w = m := Subtype.ext (funext hw)
  have hsub := profileCoordinateAction_localExponent (leadingProfileWidths d B) j A w
  have hloc := coordinateAction_localExponent A w
  rw [he] at hsub hloc
  simp only [AlgHom.comp_apply]
  rw [hsub, map_sum]
  cases j with
  | none =>
    rw [leadingProfileEval_X_none (n := n) (d := d) (B := B) m,
      splitColumnAction_lift_head, hloc, map_sum]
    apply sum_congr rfl
    intro u _
    rw [map_mul, leadingProfileEval_C]
    erw [leadingProfileEval_X_none (n := n) (d := d) (B := B) (localExponent u)]
    rw [map_mul, map_C]
    all_goals rfl
  | some j =>
    rw [leadingProfileEval_X_some (n := n) (d := d) (B := B) j m, splitColumnAction_C]
    have h : columnAction n A (centerRows n t (rowPolarization n t (monomial (stripExponent m.val) 1))) =
        centerRows n t (rowPolarization n t (coordinateAction A (monomial (stripExponent m.val) 1))) := by
      have h' := DFunLike.congr_fun (columnAction_centerRows (n := n) A)
        (rowPolarization n t (monomial (stripExponent m.val) (1 : ℂ)))
      exact h'.trans (congrArg (centerRows n t) (columnAction_rowPolarization A _))
    rw [h, hloc, map_sum, map_sum, map_sum]
    apply sum_congr rfl
    intro u _
    rw [map_mul, leadingProfileEval_C]
    erw [leadingProfileEval_X_some (n := n) (d := d) (B := B) j (localExponent u)]
    let p : MvPolynomial (Fin t) ℂ := monomial (stripExponent (localExponent u).val) 1
    let z := colourChangeKernel A u w
    change C (C z) * C (centerRows n t (rowPolarization n t p)) =
      C (centerRows n t (rowPolarization n t (C z * p)))
    have hz : C z * p = z • p := C_mul'
    rw [hz, map_smul, map_smul, smul_eq_C_mul, map_mul]

/-- The evaluation map from a profiled Euclidean word space to the leading-row image. -/
def leadingProfileWordEval (n d B : ℕ) (c : LeadingProfile B) :
    WordEuclidean (ProfileSlots (leadingProfileCounts c) (leadingProfileWidths d B)) t →ₗ[ℂ]
      MvPolynomial (Fin t) (RowPolynomial ℂ n t) :=
  (leadingProfileEval n t d B).toLinearMap.comp profileLinear

theorem leadingProfileWordEval_matrix (n d B : ℕ) (c : LeadingProfile B)
    (A : Matrix (Fin t) (Fin t) ℂ)
    (v : WordEuclidean (ProfileSlots (leadingProfileCounts c) (leadingProfileWidths d B)) t) :
    leadingProfileWordEval n d B c (wordEuclideanAction A v) =
      splitColumnAction n A (leadingProfileWordEval n d B c v) := by
  change leadingProfileEval n t d B (profileLinear (wordEuclideanAction A v)) =
    splitColumnAction n A (leadingProfileEval n t d B (profileLinear v))
  rw [profileLinear_equivariant]
  have h := DFunLike.congr_fun (leadingProfileEval_equivariant n d B A) (profileLinear v)
  simpa only [AlgHom.comp_apply] using h

theorem leadingProfileWordEval_perm (n d B : ℕ) (c : LeadingProfile B)
    (g : profilePositionGroup (leadingProfileCounts c) (leadingProfileWidths d B))
    (v : WordEuclidean (ProfileSlots (leadingProfileCounts c) (leadingProfileWidths d B)) t) :
    leadingProfileWordEval n d B c (wordEuclideanPerm g.val v) = leadingProfileWordEval n d B c v := by
  change leadingProfileEval n t d B (profileLinear (wordEuclideanPerm g.val v)) =
    leadingProfileEval n t d B (profileLinear v)
  rw [profileLinear_invariant g v]

end
end Foulkes.FixedScale.Parts
