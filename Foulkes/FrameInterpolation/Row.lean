module

public import Foulkes.FrameInterpolation.Columns
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public noncomputable section

open scoped BigOperators
open Finset Matrix MvPolynomial

namespace Foulkes.FrameInterpolation

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
variable {K : Type*} [Field K]
variable {m : ι → ℕ} {c j p : ℕ} {A : ι → τ → K}

abbrev DegreeIndex (τ : Type*) [Fintype τ] (j : ℕ) := BoxDegree (fun _ : τ => j) j

/-- The coefficient pairing with `W(y)^β`, in the indicated input and output degrees. -/
def rowPairing (m : ι → ℕ) (c j : ℕ) (A : ι → τ → K) :
    Matrix (BoxDegree m (2 * c - j)) (DegreeIndex τ j) K :=
  fun α β => (frameWeight K m c * monomial (boxExponent α) 1 *
    columnSubstitution A (monomial (boxExponent β) 1)).coeff (exponent m)

omit [DecidableEq ι] in
private theorem rowPairing_mulVec_eq (f : DegreeIndex τ j → K)
    (α : BoxDegree m (2 * c - j)) :
    (rowPairing m c j A).mulVec f α =
      (frameWeight K m c * monomial (boxExponent α) 1 *
        columnSubstitution A (boxPolynomial f)).coeff (exponent m) := by
  simp only [mulVec, dotProduct, boxPolynomial, map_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
  apply sum_congr rfl
  intro β _
  have hmon (r : K) : monomial (boxExponent β) r = C r * monomial (boxExponent β) 1 := by
    rw [C_mul_monomial, mul_one]
  unfold rowPairing
  rw [hmon (f β), map_mul]
  have hC : columnSubstitution A (C (f β)) = C (f β) := by simp [columnSubstitution]
  rw [hC, mul_left_comm, MvPolynomial.coeff_C_mul, mul_comm]

variable [Fact p.Prime] [CharP K p]

/-- The row moment matrix has full column rank. -/
theorem rowPairing_mulVec_injective (hc : c < p) (hm : ∀ i, m i < p)
    (hsize : 2 * c ≤ ∑ i, m i) (hcong : (∑ i, m i) ≡ 2 * c [MOD p]) (hj : j ≤ c)
    (hspan : ColumnsSpanAfter A m j) :
    Function.Injective (rowPairing m c j A).mulVec := by
  classical
  apply (LinearMap.ker_eq_bot (f := (rowPairing m c j A).mulVecLin)).1
  apply Matrix.ker_mulVecLin_eq_bot_iff.2
  intro f hf
  let G := boxPolynomial f
  let H := columnSubstitution A G
  have hG : G.IsHomogeneous j := boxPolynomial_isHomogeneous _
  have hH : H.IsHomogeneous j := columnSubstitution_isHomogeneous hG
  have hz : boxCoefficients m j H = 0 := by
    by_contra! hnz
    obtain ⟨F, hF, hnonzero⟩ := exists_topCoefficient_ne_zero hc hm hsize hcong hj hH hnz
    have hcoeff (α : BoxDegree m (2 * c - j)) :
        (frameWeight K m c * monomial (boxExponent α) 1 * H).coeff (exponent m) = 0 :=
      (rowPairing_mulVec_eq f α).symm.trans (congrFun hf α)
    have htrunc :
        (frameWeight K m c * boxPolynomial (boxCoefficients m (2 * c - j) F) * H).coeff
          (exponent m) = (frameWeight K m c * F * H).coeff (exponent m) := by
      simpa only [mul_right_comm] using
        (coeff_mul_boxPolynomial_boxCoefficients (m := m) (frameWeight K m c * H) hF)
    apply hnonzero
    rw [← htrunc]
    simp only [boxPolynomial, Finset.mul_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
    apply sum_eq_zero
    intro α _
    let a := boxCoefficients m (2 * c - j) F α
    have hm' : monomial (boxExponent α) a = C a * monomial (boxExponent α) 1 := by
      rw [C_mul_monomial, mul_one]
    change (frameWeight K m c * monomial (boxExponent α) a * H).coeff (exponent m) = 0
    rw [hm', mul_left_comm, mul_assoc (C a), MvPolynomial.coeff_C_mul, hcoeff, mul_zero]
  have hg : G = 0 := eq_zero_of_boxCoefficients_columnSubstitution (hj.trans_lt hc) hspan hG hz
  funext β
  simpa only [G, coeff_boxPolynomial, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Pi.zero_apply] using
    congrArg (fun P : MvPolynomial τ K => P.coeff (boxExponent β)) hg

/-- All row moments in (Z)-degree `j) can be independently prescribed by
coefficients of forms of (y)-degree `2*c-j`. -/
theorem rowPairing_vecMul_surjective (hc : c < p) (hm : ∀ i, m i < p)
    (hsize : 2 * c ≤ ∑ i, m i) (hcong : (∑ i, m i) ≡ 2 * c [MOD p]) (hj : j ≤ c)
    (hspan : ColumnsSpanAfter A m j) :
    Function.Surjective (rowPairing m c j A).vecMul :=
  (Matrix.mulVec_injective_iff.1
    (rowPairing_mulVec_injective hc hm hsize hcong hj hspan)).vecMul_surjective

end Foulkes.FrameInterpolation
