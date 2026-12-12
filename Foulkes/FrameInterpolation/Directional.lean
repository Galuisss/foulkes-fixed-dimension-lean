module

public import Foulkes.FrameInterpolation.Truncated
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

@[expose] public noncomputable section

open scoped BigOperators
open Finset MvPolynomial

namespace Foulkes.FrameInterpolation

variable {ι τ : Type*} [Fintype ι] [Fintype τ] [DecidableEq τ]
variable {K : Type*} [Field K]

/-- Substitute the linear forms whose coefficient columns are `A`. -/
def columnSubstitution (A : ι → τ → K) : MvPolynomial τ K →ₐ[K] MvPolynomial ι K :=
  aeval fun k => ∑ i, C (A i k) * X i

def directionalDerivative (v : τ → K) : Derivation K (MvPolynomial τ K) (MvPolynomial τ K) :=
  mkDerivation K (C ∘ v)

omit [Fintype τ] [DecidableEq τ] in
@[simp] theorem directionalDerivative_X (v : τ → K) (k : τ) :
    directionalDerivative v (X k) = C (v k) :=
  mkDerivation_X _ _ _

omit [Fintype τ] in
theorem directionalDerivative_single (k : τ) :
    directionalDerivative (Pi.single k (1 : K)) = pderiv k := by
  apply derivation_ext
  intro j
  simp [Pi.single_apply, apply_ite]

/-- The directional derivative at a fixed polynomial is linear in its direction. -/
def directionalAt (G : MvPolynomial τ K) : (τ → K) →ₗ[K] MvPolynomial τ K where
  toFun v := directionalDerivative v G
  map_add' v w := by
    have h : directionalDerivative (v + w) =
        directionalDerivative v + directionalDerivative w := by
      apply derivation_ext
      simp
    rw [h]
    rfl
  map_smul' r v := by
    have h : directionalDerivative (r • v) = r • directionalDerivative v := by
      apply derivation_ext
      intro i
      simp [C_mul', smul_eq_mul]
    rw [h]
    rfl

theorem directionalDerivative_isHomogeneous (v : τ → K) {j : ℕ}
    {G : MvPolynomial τ K} (hG : G.IsHomogeneous j) :
    (directionalDerivative v G).IsHomogeneous (j - 1) := by
  classical
  have hv : v = ∑ i : τ, v i • Pi.single i (1 : K) := by
    funext k
    simp [Pi.single_apply, Finset.sum_apply]
  change (directionalAt G v).IsHomogeneous _
  rw [hv, map_sum]
  apply IsHomogeneous.sum
  intro i _
  rw [map_smul]
  change v i • directionalDerivative (Pi.single i 1) G ∈ homogeneousSubmodule τ K (j - 1)
  rw [directionalDerivative_single]
  exact Submodule.smul_mem _ _ hG.pderiv

omit [Fintype τ] [DecidableEq τ] in
theorem pderiv_columnSubstitution [DecidableEq ι] (A : ι → τ → K) (i : ι)
    (G : MvPolynomial τ K) :
    pderiv i (columnSubstitution A G) = columnSubstitution A (directionalDerivative (A i) G) := by
  have hX (k : τ) : pderiv i (columnSubstitution A (X k)) = C (A i k) := by
    simp only [columnSubstitution, aeval_X, map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true]
  induction G using MvPolynomial.induction_on with
  | C r => simp [columnSubstitution, derivation_C]
  | add F G hF hG => simp [hF, hG]
  | mul_X G k hG =>
    rw [map_mul, pderiv_mul, hG, hX, Derivation.leibniz]
    simp [smul_eq_mul, columnSubstitution, mul_comm, add_comm]

end Foulkes.FrameInterpolation
