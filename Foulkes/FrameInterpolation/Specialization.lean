module

public import Foulkes.FrameInterpolation.RowReadout
public import Foulkes.FrameInterpolation.Capacity

@[expose] public noncomputable section

open scoped BigOperators
open Finset MvPolynomial

namespace Foulkes.FrameInterpolation

variable {ι : Type*} [Fintype ι]
variable {K : Type*} [Field K]
variable {m : ι → ℕ} {c e : ℕ}

/-- The part of the row specialization in the individual variables and the variable
`v`, including the prescribed powers `yᵢ^C`. -/
def specializationYV (K : Type*) [Field K] (m : ι → ℕ) (c e : ℕ) :
    Polynomial (MvPolynomial ι K) :=
  Polynomial.monomial (e - 2 * c) (monomial (exponent fun i => e - m i) 1) *
    ∏ i, weightFactor K m i

/-- The top (v)- and (y)-coefficients in the specialization are the moments of
the frame weight. -/
theorem specializationYV_top (he : 2 * c ≤ e) (hm : ∀ i, m i ≤ e)
    (G : MvPolynomial ι K) :
    ((specializationYV K m c e * Polynomial.C G).coeff e).coeff (exponent fun _ => e) =
      (frameWeight K m c * G).coeff (exponent m) := by
  unfold specializationYV
  rw [Polynomial.coeff_mul_C]
  have hv := Polynomial.coeff_monomial_mul (∏ i, weightFactor K m i)
    (e - 2 * c) (2 * c) (monomial (exponent fun i => e - m i) 1)
  rw [show 2 * c + (e - 2 * c) = e by omega] at hv
  rw [hv]
  have hindex : exponent (fun i => e - m i) + exponent m = exponent (fun _ : ι => e) := by
    ext i
    simp only [Finsupp.add_apply, exponent_apply]
    exact Nat.sub_add_cancel (hm i)
  change (monomial (exponent fun i => e - m i) 1 * frameWeight K m c * G).coeff _ = _
  rw [mul_assoc, ← hindex, coeff_monomial_mul, one_mul]

end Foulkes.FrameInterpolation
