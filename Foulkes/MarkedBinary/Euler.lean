import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators
noncomputable section

abbrev Binary := MvPolynomial (Fin 2) ℂ

/-- The degree-one polynomial with the given two coordinates. -/
def binaryLinear (x : Fin 2 → ℂ) : Binary := ∑ i, C (x i) * X i

theorem binaryLinear_homogeneous (x : Fin 2 → ℂ) : (binaryLinear x).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro i _
  exact isHomogeneous_C_mul_X _ _

/-- Summing the derivative-polarization identity over the two coordinate
directions adds two to the homogeneous Euler weight. -/
theorem binary_euler_after_multiplication {n : ℕ} (S : Binary) (hS : S.IsHomogeneous n) :
    (∑ k : Fin 2, pderiv k (X k * S)) = (n+2) • S := by
  simp only [pderiv_mul, pderiv_X, Pi.single_eq_same, one_mul, Finset.sum_add_distrib, sum_const,
    Finset.card_univ, Fintype.card_fin, hS.sum_X_mul_pderiv]
  rw [add_comm, ← add_smul]

/-- The top-marker equation cannot survive for more than two markers. This
uses the genuine binary directional multiplication and differentiation maps. -/
theorem top_marker_euler_zero {b q : ℕ} (hq : 3 ≤ q) (hqb : q ≤ b)
    (x : Fin b → Fin 2 → ℂ) (G : Binary →ₗ[ℂ] ℂ) (D : Fin b → Binary →ₗ[ℂ] ℂ)
    (polar : ∀ i S, S.IsHomogeneous (b-q) → D i (binaryLinear (x i)*S) = -G S)
    (shear : ∀ k T, T.IsHomogeneous (b-q+1) →
      (∑ i, x i k * D i T) + G (pderiv k T) = 0)
    (S : Binary) (hS : S.IsHomogeneous (b-q)) : G S = 0 := by
  have hhom (k : Fin 2) : (X k * S).IsHomogeneous (b-q+1) := by
    simpa [Nat.add_comm] using (isHomogeneous_X ℂ k).mul hS
  have hh : (∑ k : Fin 2, ((∑ i, x i k * D i (X k * S)) + G (pderiv k (X k * S)))) = 0 :=
    Finset.sum_eq_zero fun k _ => shear k (X k * S) (hhom k)
  have hfirst (i : Fin b) : (∑ k : Fin 2, x i k * D i (X k * S)) = -G S := by
    rw [← polar i S hS, binaryLinear, Finset.sum_mul, map_sum]
    apply sum_congr rfl
    intro k _
    rw [mul_assoc, C_mul', map_smul, smul_eq_mul]
  rw [Finset.sum_add_distrib, sum_comm, ← map_sum, binary_euler_after_multiplication S hS,
    map_nsmul] at hh
  simp only [hfirst, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg] at hh
  have hnum : ((b : ℂ) - (b-q+2 : ℕ)) ≠ 0 := by
    have hlt : b-q+2 < b := by omega
    exact sub_ne_zero.mpr (fun h => hlt.ne' (Nat.cast_injective (R := ℂ) h))
  have hz : ((b : ℂ) - (b-q+2 : ℕ)) * G S = 0 := by
    linear_combination -hh
  exact (mul_eq_zero.mp hz).resolve_left hnum

end
end Foulkes.MarkedBinary
