import Foulkes.MarkedBinary.RootChart
import Foulkes.MarkedBinary.RootWeightedJets

namespace Foulkes.MarkedBinary.RootResidues
open Polynomial Finset Matrix
open scoped BigOperators Classical
noncomputable section
variable {b d : ℕ}

abbrev K (b : ℕ) := RootField (Fin b)
abbrev R (b : ℕ) := RootRing (Fin b)

theorem test_coefficients {F : Type*} [Field F] (N : ℕ) (f : F[X] →ₗ[F] F)
    (P : F[X]) (hp : ∀ k, N ≤ k → P.coeff k = 0) :
    ∑ i : Fin N, f (X ^ i.val) * P.coeff i.val = f P := by
  have he : ∑ i : Fin N, P.coeff i.val • (X ^ i.val : F[X]) = P := by
    apply Polynomial.ext
    intro k
    rw [finsetSum_coeff]
    by_cases hk : k < N
    · rw [sum_eq_single (⟨k,hk⟩ : Fin N)]
      · simp
      · intro i _ hi
        have hne : k ≠ i.val := fun h => hi (Fin.ext h.symm)
        simp [Polynomial.coeff_X_pow,hne]
      · simp
    · rw [hp k (le_of_not_gt hk)]
      exact sum_eq_zero fun i _ => by
        have hne : k ≠ i.val := by omega
        simp [Polynomial.coeff_X_pow,hne]
  have h := congrArg f he
  simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using h

def spec (b : ℕ) : CoeffRing b →+* K b := rootFieldMap.comp (chart b).toRingHom

theorem spec_zero (p : CoeffRing b) (hp : p.IsHomogeneous d) (h : spec b p = 0) : p = 0 :=
  chart_zero p hp (IsFractionRing.injective (R b) (K b) (by rw [map_zero]; exact h))

def input (b : ℕ) : Fin (b+1) → K b := fun i => spec b (MvPolynomial.X i)

theorem input_polynomial (b : ℕ) :
    coefficientPolynomial (input b) = HermiteJets.nodePolynomial rootNode := by
  rw [← rootPolynomial_map]
  apply Polynomial.ext
  intro k
  rw [coeff_coefficientPolynomial,coeff_map]
  split
  · rename_i hk
    exact congrArg rootFieldMap (chart_X (⟨k,hk⟩ : Fin (b+1)))
  · rename_i hk
    have he : (rootPolynomial (V:=Fin b)).natDegree = b := by simp [rootPolynomial]
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (rootPolynomial (V:=Fin b)).natDegree < k),
      map_zero]

def testVector (g : Fin b → R b) (k : Fin (2*b-1)) : K b :=
  weightedFunctional g (X ^ k.val)

theorem test_annihilates (g : Fin b → R b) :
    testVector g ᵥ* wronskianMatrix (input b) = 0 := by
  have ht (y : Fin (b+1) → K b) :
      testVector g ⬝ᵥ (wronskianMatrix (input b) *ᵥ y) = 0 := by
    simp only [dotProduct,wronskianMatrix_mulVec,testVector]
    rw [test_coefficients _ _ _ (fun k hk =>
      polynomialWronskian_coeff_zero_of_high hk (input b) y),
      input_polynomial,weightedFunctional_wronskian]
  funext i
  have h := ht (Pi.single i 1)
  rw [dotProduct_mulVec] at h
  simpa using h

theorem wronskian_homogeneous (k : Fin (2*b-1)) (j : Fin (b+1)) :
    (universalWronskian ℂ b k j).IsHomogeneous 1 := by
  have he : polynomialWronskian (coefficientPolynomial
      (MvPolynomial.X : Fin (b+1) → CoeffRing b)) (monomial j.val 1) =
      ∑ i : Fin (b+1), polynomialWronskian
        (monomial i.val (MvPolynomial.X i)) (monomial j.val 1) := by
    simp only [coefficientPolynomial, polynomialWronskian,map_sum,sum_mul,sum_sub_distrib]
  simp only [universalWronskian,wronskianMatrix,Matrix.of_apply,he,finsetSum_coeff,
    polynomialWronskian_monomial,mul_one,coeff_monomial]
  apply MvPolynomial.IsHomogeneous.sum
  intro i _
  split
  · simpa using MvPolynomial.isHomogeneous_C_mul_X ((j.val:ℂ)-i.val) i
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem vanish_of_specialization (bound : UniversalWronskianSyzygyBound)
    (hb : 4 ≤ b) (hd : d+4 ≤ b) {g : Fin b → R b}
    {φ : Fin (2*b-1) → CoeffRing b} (hφ : ∀ i, (φ i).IsHomogeneous d)
    (h : ∀ i, spec b (φ i) = testVector g i) : φ = 0 := by
  apply bound hb hd _ hφ
  funext j
  apply spec_zero _ (d:=d+1)
  · unfold vecMul dotProduct
    apply MvPolynomial.IsHomogeneous.sum
    exact fun i _ => (hφ i).mul (wronskian_homogeneous i j)
  · have hm : (universalWronskian ℂ b).map (spec b) = wronskianMatrix (input b) :=
      wronskianMatrix_map (spec b) _
    have ht := congrFun (test_annihilates g) j
    rw [← hm] at ht
    simpa only [vecMul,dotProduct,map_sum,map_mul,h,Matrix.map_apply,Pi.zero_apply] using ht

end
end Foulkes.MarkedBinary.RootResidues
