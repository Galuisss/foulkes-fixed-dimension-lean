import Foulkes.Parts.TriangularAction
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Permutation

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset OAI.Problem346.FiniteCharacter

noncomputable section

variable {I : Type} [Fintype I] {t : ℕ}

abbrev WordEuclidean (I : Type) [Fintype I] (t : ℕ) :=
  EuclideanSpace ℂ (PositionColourings I (Fin t))

def wordMatrix (A : Matrix (Fin t) (Fin t) ℂ) :
    Matrix (PositionColourings I (Fin t)) (PositionColourings I (Fin t)) ℂ :=
  Matrix.of (colourChangeKernel A)

theorem wordMatrix_conjTranspose (A : Matrix (Fin t) (Fin t) ℂ) :
    (wordMatrix (I := I) A).conjTranspose = wordMatrix A.conjTranspose := by
  ext u w
  simp only [Matrix.conjTranspose_apply, wordMatrix, Matrix.of_apply, colourChangeKernel, star_prod]

/-- Matrix substitution on the finite Euclidean space of all words. -/
def wordEuclideanAction (A : Matrix (Fin t) (Fin t) ℂ) : WordEuclidean I t →ₗ[ℂ] WordEuclidean I t :=
  (wordMatrix A).toEuclideanLin

theorem wordEuclideanAction_apply (A : Matrix (Fin t) (Fin t) ℂ) (v : WordEuclidean I t)
    (u : PositionColourings I (Fin t)) :
    wordEuclideanAction A v u =
      ∑ w : PositionColourings I (Fin t), v w * colourChangeKernel A u w := by
  change ((wordMatrix A).toLpLin 2 2 v) u = _
  rw [Matrix.toLpLin_apply]
  change (Matrix.mulVec (wordMatrix A) (WithLp.ofLp v)) u = _
  simp only [Matrix.mulVec, dotProduct, wordMatrix, Matrix.of_apply]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem wordEuclideanAction_adjoint (A : Matrix (Fin t) (Fin t) ℂ) :
    (wordEuclideanAction (I := I) A).adjoint = wordEuclideanAction A.conjTranspose := by
  rw [wordEuclideanAction, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, wordMatrix_conjTranspose]
  rfl

/-- Permute slots in a Euclidean word space. -/
def wordEuclideanPerm (g : Equiv.Perm I) : WordEuclidean I t →ₗ[ℂ] WordEuclidean I t :=
  (((MulAction.toPermHom (Equiv.Perm I) (PositionColourings I (Fin t)) g)⁻¹).permMatrix ℂ).toEuclideanLin

theorem wordEuclideanPerm_apply (g : Equiv.Perm I) (v : WordEuclidean I t) (u : PositionColourings I (Fin t)) :
    wordEuclideanPerm g v u = v (g⁻¹ • u) := by
  dsimp [wordEuclideanPerm, Matrix.toLpLin_apply]
  rw [Matrix.permMatrix_mulVec]
  rfl

theorem wordEuclideanPerm_adjoint (g : Equiv.Perm I) :
    (wordEuclideanPerm (t := t) g).adjoint = wordEuclideanPerm g⁻¹ := by
  simp only [wordEuclideanPerm, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_permMatrix, map_inv]

end
end Foulkes.FixedScale.Parts
