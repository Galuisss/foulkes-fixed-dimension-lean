import Foulkes.MarkedBinary.WronskianAugmentFiber
import Foulkes.MarkedBinary.WronskianPolynomialComplex

namespace Foulkes.MarkedBinary

open Module TensorProduct Polynomial MvPolynomial Matrix Finset
open scoped Classical BigOperators TensorProduct
noncomputable section

variable {K : Type} [Field K]

theorem universalWronskian_self (b : ℕ) :
    universalWronskian K b *ᵥ MvPolynomial.X = 0 :=
  wronskianMatrix_mulVec_self _

theorem universalWronskian_homogeneous (b : ℕ) (k : Fin (2*b-1)) (j : Fin (b+1)) :
    (universalWronskian K b k j).IsHomogeneous 1 := by
  let R := MvPolynomial (Fin (b+1)) K
  have hs :
      polynomialWronskian (coefficientPolynomial (MvPolynomial.X : Fin (b+1) → R))
        (Polynomial.monomial j.val (1:R)) =
        ∑ i : Fin (b+1), polynomialWronskian (Polynomial.monomial i.val (MvPolynomial.X i))
          (Polynomial.monomial j.val (1:R)) := by
    simp only [coefficientPolynomial,polynomialWronskian,map_sum,sum_mul,sum_sub_distrib]
  change IsHomogeneous ((polynomialWronskian
    (coefficientPolynomial (MvPolynomial.X : Fin (b+1) → R))
    (Polynomial.monomial j.val (1:R))).coeff k.val) 1
  rw [hs,Polynomial.finsetSum_coeff]
  apply IsHomogeneous.sum
  intro i _
  rw [polynomialWronskian_monomial,Polynomial.coeff_monomial]
  split_ifs
  · have he : ((j.val : R) - (i.val : R)) =
        MvPolynomial.C ((j.val:K)-(i.val:K)) := by simp
    rw [mul_one,he]
    simpa using (isHomogeneous_C (Fin (b+1)) ((j.val:K)-(i.val:K))).mul
      (isHomogeneous_X K i)
  · exact isHomogeneous_zero _ _ _

theorem universalWronskian_aeval {b : ℕ} (x : WronskianInput K b) :
    (universalWronskian K b).map (MvPolynomial.aeval x) = wronskianMatrix x := by
  change (wronskianMatrix MvPolynomial.X).map (MvPolynomial.aeval x).toRingHom = _
  rw [wronskianMatrix_map]
  congr 1
  funext i
  simp [Function.comp_apply]

/-- The row and column counts for the determinant augmentation in n+1
alternating slots. -/
def wronskianAugmentIndex (n : ℕ) :
    Fin (n+3+1) ⊕ Fin (n+2) ≃ Fin ((2*(n+3)-1)+1) :=
  Fintype.equivOfCardEq (by simp; omega)

def wronskianAugmentAlternating (n : ℕ) :
    (WronskianOutput K (n+3)) [⋀^Fin (n+2)]→ₗ[K] CoefficientRing K (n+3) :=
  normalizedAugmentationAlternating (wronskianAugmentIndex n)
    (universalWronskian K (n+3)) (universalWronskian_self (n+3))

/-- Polynomial-valued determinant pairing with the tail of the Wronskian
complex. -/
def wronskianAugmentLinear (n : ℕ) :
    tensorPower K (WronskianChain K (n+3)) (n+1) →ₗ[K]
      (WronskianOutput K (n+3) →ₗ[K] CoefficientRing K (n+3)) :=
  tensorPowerLift (n+1) ((wronskianAugmentAlternating n).toMultilinearMap.curryRight.compLinearMap
    (fun _ => LinearMap.fst K _ _))

theorem wronskianAugmentLinear_pure (n : ℕ) (u : Fin (n+1) → WronskianChain K (n+3))
    (z : WronskianOutput K (n+3)) :
    wronskianAugmentLinear n (pureTensor (n+1) u) z =
      wronskianAugmentAlternating n (Fin.snoc (fun i => (u i).1) z) := by
  rw [wronskianAugmentLinear,tensorPowerLift_pureTensor]
  rfl

theorem wronskianAugment_homogeneous (n : ℕ) (u : tensorPower K (WronskianChain K (n+3)) (n+1))
    (z : WronskianOutput K (n+3)) :
    (wronskianAugmentLinear n u z).IsHomogeneous (n+2) := by
  have hn : u ∈ Submodule.span K (Set.range (pureTensor (K:=K) (M:=WronskianChain K (n+3)) (n+1))) := by
    rw [span_pureTensor]
    trivial
  refine Submodule.span_induction
    (p:=fun u _ => (wronskianAugmentLinear n u z).IsHomogeneous (n+2)) ?_ ?_ ?_ ?_ hn
  · rintro _ ⟨v,rfl⟩
    rw [wronskianAugmentLinear_pure]
    exact normalizedAugmentation_homogeneous (by omega) (wronskianAugmentIndex n) _
      (universalWronskian_self (n+3)) (universalWronskian_homogeneous (n+3)) _
  · simp [isHomogeneous_zero]
  · intro x y _ _ hx hy
    simp only [map_add, LinearMap.add_apply]
    exact hx.add hy
  · intro c x _ hx
    simp only [map_smul,LinearMap.smul_apply,Algebra.smul_def]
    change (MvPolynomial.C c * wronskianAugmentLinear n x z).IsHomogeneous (n+2)
    simpa only [zero_add] using (isHomogeneous_C (Fin (n+3+1)) c).mul hx

/-- Specialization gives a scalar-valued determinant pairing on one fiber. -/
def wronskianAugmentAt (n : ℕ) (x : WronskianInput K (n+3)) :
    tensorPower K (WronskianChain K (n+3)) (n+1) →ₗ[K]
      (WronskianOutput K (n+3) →ₗ[K] K) :=
  tensorPowerLift (n+1) ((pointAugmentation (wronskianAugmentIndex n) (universalWronskian K (n+3))
    (universalWronskian_self (n+3)) x).toMultilinearMap.curryRight.compLinearMap
      (fun _ => LinearMap.fst K _ _))

theorem wronskianAugmentAt_pure (n : ℕ) (x : WronskianInput K (n+3))
    (u : Fin (n+1) → WronskianChain K (n+3)) (z : WronskianOutput K (n+3)) :
    wronskianAugmentAt n x (pureTensor (n+1) u) z =
      pointAugmentation (wronskianAugmentIndex n) (universalWronskian K (n+3))
        (universalWronskian_self (n+3)) x (Fin.snoc (fun i => (u i).1) z) := by
  rw [wronskianAugmentAt,tensorPowerLift_pureTensor]
  rfl

theorem wronskianAugmentAt_aeval (n : ℕ) (x : WronskianInput K (n+3))
    (u : tensorPower K (WronskianChain K (n+3)) (n+1)) (z : WronskianOutput K (n+3)) :
    wronskianAugmentAt n x u z = MvPolynomial.aeval x (wronskianAugmentLinear n u z) := by
  have he : ((LinearMap.applyₗ (R:=K) z).comp (wronskianAugmentAt n x)) =
      (MvPolynomial.aeval x).toLinearMap.comp ((LinearMap.applyₗ (R:=K) z).comp (wronskianAugmentLinear n)) := by
    apply tensorPowerLift_ext
    intro v
    change wronskianAugmentAt n x (pureTensor (n+1) v) z =
      MvPolynomial.aeval x (wronskianAugmentLinear n (pureTensor (n+1) v) z)
    rw [wronskianAugmentAt_pure,wronskianAugmentLinear_pure]
    rfl
  exact DFunLike.congr_fun he u

variable [CharZero K] [Invertible (2 : K)]

def wronskianAugmentMatrix (n : ℕ) :
    Matrix (Fin (2*(n+3)-1))
      (Fin (Module.finrank K (WronskianTensorSpace K (n+3) n 0)))
      (CoefficientRing K (n+3)) :=
  Matrix.of fun i j => wronskianAugmentLinear n
    (wronskianTensorBasis (n+3) n 0 j).val (Pi.single i 1)

omit [CharZero K] in
theorem wronskianAugmentMatrix_homogeneous (n : ℕ) (i j) :
    (wronskianAugmentMatrix (K:=K) n i j).IsHomogeneous (n+2) :=
  wronskianAugment_homogeneous n _ _

end
end Foulkes.MarkedBinary
