import Foulkes.MarkedBinary.WronskianMatrix
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace Foulkes.MarkedBinary
open Matrix MvPolynomial

/-- Vanishing in the degree range produced by cubic root differences. -/
def UniversalWronskianSyzygyBound : Prop :=
  ∀ {b d : ℕ}, 4 ≤ b → d+4 ≤ b → ∀ φ : Fin (2*b-1) → MvPolynomial (Fin (b+1)) ℂ,
    (∀ i, (φ i).IsHomogeneous d) → φ ᵥ* universalWronskian ℂ b = 0 → φ = 0

end Foulkes.MarkedBinary
