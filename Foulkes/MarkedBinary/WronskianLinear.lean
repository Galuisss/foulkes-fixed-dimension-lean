import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic

namespace Foulkes.MarkedBinary

open Polynomial
noncomputable section

section Ring

variable {K : Type*} [CommRing K]

/-- The binary Jacobian on an affine polynomial chart. -/
def polynomialWronskian (A B : K[X]) : K[X] :=
  A * B.derivative - A.derivative * B

theorem polynomialWronskian_sub (A B C : K[X]) :
    polynomialWronskian A (B-C) = polynomialWronskian A B-polynomialWronskian A C := by
  simp only [polynomialWronskian,derivative_sub,mul_sub]
  ring

theorem polynomialWronskian_C_mul (A B : K[X]) (c : K) :
    polynomialWronskian A (Polynomial.C c * B) = Polynomial.C c * polynomialWronskian A B := by
  simp only [polynomialWronskian, derivative_mul, derivative_C, zero_mul,mul_sub]
  ring

theorem polynomialWronskian_self (A : K[X]) : polynomialWronskian A A = 0 := by
  rw [polynomialWronskian,mul_comm A,sub_self]

end Ring

variable {K : Type*} [Field K] [CharZero K]

private theorem natDegree_eq_of_wronskian_zero {A B : K[X]} (hA : A≠0) (hB : B≠0)
    (h : polynomialWronskian A B = 0) : A.natDegree=B.natDegree := by
  have hh := congrArg Polynomial.leadingCoeff (sub_eq_zero.mp h)
  simp only [leadingCoeff_mul,leadingCoeff_derivative] at hh
  have he : (A.natDegree:K)*A.leadingCoeff*B.leadingCoeff =
      (B.natDegree:K)*A.leadingCoeff*B.leadingCoeff := by linear_combination -hh
  exact_mod_cast (mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hA)
    (mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hB) he))

/-- The Wronskian matrix at a nonzero binary form has the single expected
kernel line. -/
theorem polynomialWronskian_eq_zero_iff {A B : K[X]} (hA : A≠0) :
    polynomialWronskian A B=0 ↔ ∃ c : K, B=Polynomial.C c * A := by
  constructor
  · intro h
    by_cases hb : B=0
    · exact ⟨0,by simp [hb]⟩
    let c := B.leadingCoeff / A.leadingCoeff
    let Q := Polynomial.C c * A
    have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hb) (leadingCoeff_ne_zero.mpr hA)
    have hQ : Q≠0 := mul_ne_zero (C_ne_zero.mpr hc) hA
    have hdeg : B.degree=Q.degree := by
      rw [degree_eq_natDegree hb,degree_eq_natDegree hQ]
      have hq : Q.natDegree=A.natDegree := natDegree_C_mul hc
      rw [hq,natDegree_eq_of_wronskian_zero hA hb h]
    have hlc : B.leadingCoeff=Q.leadingCoeff := by
      dsimp [Q,c]
      rw [leadingCoeff_mul,leadingCoeff_C,div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hA)]
    refine ⟨c,?_⟩
    by_contra hn
    have hlt := degree_sub_lt_left hdeg hb hlc
    have hW : polynomialWronskian A (B-Q)=0 := by
      rw [polynomialWronskian_sub,h]
      dsimp [Q]
      rw [polynomialWronskian_C_mul,polynomialWronskian_self,mul_zero,sub_zero]
    have hBn : B-Q ≠ 0 := sub_ne_zero.mpr hn
    have he := natDegree_eq_of_wronskian_zero hA hBn hW
    rw [degree_eq_natDegree hBn,degree_eq_natDegree hb,← he,natDegree_eq_of_wronskian_zero hA hb h] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨c,rfl⟩
    rw [polynomialWronskian_C_mul,polynomialWronskian_self,mul_zero]

end
end Foulkes.MarkedBinary
