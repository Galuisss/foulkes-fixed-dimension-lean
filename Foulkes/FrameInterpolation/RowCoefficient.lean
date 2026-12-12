module

public import Foulkes.FrameInterpolation.Weight

@[expose] public noncomputable section

open scoped BigOperators
open MvPolynomial

namespace Foulkes.FrameInterpolation

variable {X Y Z : Type*} [Fintype Y] [Fintype Z] {K : Type*} [Field K]
variable {b : ℕ}

/-- The normalized coefficient of a single row in the expansion of the split
product and the incident-vector powers. -/
def ordinaryRowCoefficient (e : ℕ) (Q : MvPolynomial (X ⊕ Y) K)
    (W : Z → MvPolynomial (X ⊕ Y) K) (dx : X →₀ ℕ) (dz : Z →₀ ℕ) : K :=
  (∏ z : Z, ((dz z).factorial : K)⁻¹) *
    (Q * ∏ z : Z, W z ^ dz z).coeff (dx.sumElim (exponent (fun _ : Y => e)))

variable [Fintype X]

/-- One row's split forms before extracting coefficients. -/
def rowSplitProduct (L : Fin b → X ⊕ Y → K) : MvPolynomial (X ⊕ Y) K :=
  ∏ k : Fin b, ∑ l : X ⊕ Y, C (L k l) * MvPolynomial.X l

/-- A linear combination in the auxiliary variables of one row. -/
def rowVectorForm (W : Y → K) : MvPolynomial (X ⊕ Y) K :=
  ∑ y : Y, C (W y) * MvPolynomial.X (Sum.inr y)

end Foulkes.FrameInterpolation
