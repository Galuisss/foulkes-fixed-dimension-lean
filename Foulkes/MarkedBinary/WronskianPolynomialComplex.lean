import Foulkes.MarkedBinary.WronskianTensorComplex
import Foulkes.MarkedBinary.PolynomialDescent
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace Foulkes.MarkedBinary

open Module Matrix Polynomial MvPolynomial Finset
open scoped Classical BigOperators TensorProduct
noncomputable section

variable {K : Type} [Field K] [CharZero K] [Invertible (2 : K)]

omit [CharZero K] [Invertible (2 : K)] in
private theorem coefficientPolynomial_add {b : ℕ} (x y : WronskianInput K b) :
    coefficientPolynomial (x+y) = coefficientPolynomial x + coefficientPolynomial y := by
  simp [coefficientPolynomial,sum_add_distrib]

omit [CharZero K] [Invertible (2 : K)] in
private theorem coefficientPolynomial_smul {b : ℕ} (c : K) (x : WronskianInput K b) :
    coefficientPolynomial (c • x) = Polynomial.C c * coefficientPolynomial x := by
  simp [coefficientPolynomial,mul_sum,Polynomial.C_mul_monomial,smul_eq_mul]

omit [CharZero K] [Invertible (2 : K)] in
private theorem wronskianMatrix_add {b : ℕ} (x y : WronskianInput K b) :
    wronskianMatrix (x+y) = wronskianMatrix x + wronskianMatrix y := by
  ext i j
  have h (A B C₀ : K[X]) : polynomialWronskian (A+B) C₀ =
      polynomialWronskian A C₀+polynomialWronskian B C₀ := by
    simp only [polynomialWronskian,derivative_add,add_mul]
    ring
  simp only [wronskianMatrix,Matrix.of_apply,Matrix.add_apply,coefficientPolynomial_add,h,coeff_add]

omit [CharZero K] [Invertible (2 : K)] in
private theorem wronskianMatrix_smul {b : ℕ} (c : K) (x : WronskianInput K b) :
    wronskianMatrix (c • x) = c • wronskianMatrix x := by
  ext i j
  have h (A B : K[X]) : polynomialWronskian (Polynomial.C c * A) B =
      Polynomial.C c * polynomialWronskian A B := by
    simp only [polynomialWronskian,derivative_mul,derivative_C,zero_mul,zero_add]
    ring
  simp only [wronskianMatrix,Matrix.of_apply,Matrix.smul_apply,coefficientPolynomial_smul,
    h,Polynomial.coeff_C_mul,smul_eq_mul]

omit [CharZero K] [Invertible (2 : K)] in
private theorem chainDifferential_add {b : ℕ} (x y : WronskianInput K b) :
    wronskianChainDifferential (x+y) =
      wronskianChainDifferential x + wronskianChainDifferential y := by
  apply LinearMap.ext
  rintro ⟨w,u,c⟩
  change (wronskianMatrix (x+y) *ᵥ u,c • (x+y),(0:K)) =
    (wronskianMatrix x *ᵥ u,c • x,(0:K))+(wronskianMatrix y *ᵥ u,c • y,(0:K))
  simp [wronskianMatrix_add,Matrix.add_mulVec,smul_add]

omit [CharZero K] [Invertible (2 : K)] in
private theorem chainDifferential_smul {b : ℕ} (c : K) (x : WronskianInput K b) :
    wronskianChainDifferential (c • x) = c • wronskianChainDifferential x := by
  apply LinearMap.ext
  rintro ⟨w,u,e⟩
  change (wronskianMatrix (c • x) *ᵥ u,e • (c • x),(0:K)) = c • (wronskianMatrix x *ᵥ u,e • x,(0:K))
  rw [wronskianMatrix_smul,Matrix.smul_mulVec]
  change (c • (wronskianMatrix x *ᵥ u),e • (c • x),(0:K)) =
    (c • (wronskianMatrix x *ᵥ u),c • (e • x),c • (0:K))
  rw [smul_comm e c,smul_zero]

omit [CharZero K] [Invertible (2 : K)] in
private theorem tensorPowerOddSum_add {M : Type} [AddCommGroup M] [Module K M]
    (p d e : Module.End K M) (n : ℕ) :
    tensorPowerOddSum p (d+e) n = tensorPowerOddSum p d n + tensorPowerOddSum p e n := by
  induction n with
  | zero => simp [tensorPowerOddSum]
  | succ n ih =>
    change tensorOddSum p (d+e) (tensorPowerOddSum p (d+e) n) =
      tensorOddSum p d (tensorPowerOddSum p d n) + tensorOddSum p e (tensorPowerOddSum p e n)
    rw [ih]
    apply TensorProduct.ext'
    intro x y
    simp [TensorProduct.add_tmul,TensorProduct.tmul_add]
    abel

omit [CharZero K] [Invertible (2 : K)] in
private theorem tensorPowerOddSum_smul {M : Type} [AddCommGroup M] [Module K M]
    (p d : Module.End K M) (c : K) (n : ℕ) :
    tensorPowerOddSum p (c • d) n = c • tensorPowerOddSum p d n := by
  induction n with
  | zero => simp [tensorPowerOddSum]
  | succ n ih =>
    change tensorOddSum p (c • d) (tensorPowerOddSum p (c • d) n) =
      c • tensorOddSum p d (tensorPowerOddSum p d n)
    rw [ih]
    apply TensorProduct.ext'
    intro x y
    simp [TensorProduct.tmul_smul,← TensorProduct.smul_tmul',smul_add]

/-- The fiber differential depends linearly on the coefficients of A. -/
def wronskianFiberDifferentialLinear (b n k : ℕ) : WronskianInput K b →ₗ[K]
    (WronskianTensorSpace K b n (k+1) →ₗ[K] WronskianTensorSpace K b n k) where
  toFun x := wronskianTensorDifferential x n k
  map_add' x y := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    change tensorPowerOddSum _ (wronskianChainDifferential (x+y)) _ u.val =
      tensorPowerOddSum _ (wronskianChainDifferential x) _ u.val +
        tensorPowerOddSum _ (wronskianChainDifferential y) _ u.val
    rw [chainDifferential_add,tensorPowerOddSum_add,LinearMap.add_apply]
  map_smul' c x := by
    apply LinearMap.ext
    intro u
    apply Subtype.ext
    change tensorPowerOddSum _ (wronskianChainDifferential (c • x)) _ u.val =
      c • tensorPowerOddSum _ (wronskianChainDifferential x) _ u.val
    rw [chainDifferential_smul,tensorPowerOddSum_smul,LinearMap.smul_apply]

instance wronskianTensorSpace_finite (b n k : ℕ) :
    Module.Finite K (WronskianTensorSpace K b n k) := by
  let bU := Pi.basisFun K (Fin (b+1))
  let bV := Pi.basisFun K (Fin (2*b-1))
  let B := tensorWordBasis (ThreeTermSpace.threeTermBasis bU bV) (n+1)
  let _ : Module.Finite K (tensorPower K (WronskianChain K b) (n+1)) := Module.Finite.of_basis B
  infer_instance

set_option backward.isDefEq.respectTransparency false in
def wronskianTensorBasis (b n k : ℕ) :
    Basis (Fin (Module.finrank K (WronskianTensorSpace K b n k))) K (WronskianTensorSpace K b n k) :=
  let _ : Module.Free K (WronskianTensorSpace K b n k) := by
    exact Module.Free.of_divisionRing K (WronskianTensorSpace K b n k)
  Module.finBasis K _

def wronskianPolynomialDifferential (b n k : ℕ) :
    Matrix (Fin (Module.finrank K (WronskianTensorSpace K b n k)))
      (Fin (Module.finrank K (WronskianTensorSpace K b n (k+1)))) (MvPolynomial (Fin (b+1)) K) :=
  Matrix.of fun i j => ∑ l : Fin (b+1), MvPolynomial.X l *
    MvPolynomial.C ((wronskianTensorBasis b n k).repr
      (wronskianTensorDifferential (Pi.single l 1) n k (wronskianTensorBasis b n (k+1) j)) i)

omit [CharZero K] in
theorem wronskianPolynomialDifferential_homogeneous (b n k : ℕ) (i j) :
    (wronskianPolynomialDifferential (K:=K) b n k i j).IsHomogeneous 1 := by
  simp only [wronskianPolynomialDifferential,Matrix.of_apply]
  apply IsHomogeneous.sum
  intro l _
  exact (isHomogeneous_X K l).mul (isHomogeneous_C _ _)

omit [CharZero K] in
theorem wronskianPolynomialDifferential_aeval (b n k : ℕ) (x : WronskianInput K b) :
    (wronskianPolynomialDifferential (K:=K) b n k).map (aeval x) =
      LinearMap.toMatrix (wronskianTensorBasis b n (k+1)) (wronskianTensorBasis b n k)
        (wronskianTensorDifferential x n k) := by
  ext i j
  simp only [wronskianPolynomialDifferential,Matrix.map_apply,Matrix.of_apply,
    map_sum,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_C,LinearMap.toMatrix_apply]
  have hx : (∑ l : Fin (b+1), x l • (Pi.single l (1:K))) = x := by
    funext l
    simp [Pi.single_apply]
  have he := congrArg (wronskianFiberDifferentialLinear (K:=K) b n k) hx
  simp only [map_sum,map_smul] at he
  have hw := DFunLike.congr_fun he (wronskianTensorBasis b n (k+1) j)
  have hr := congrArg (fun z => (wronskianTensorBasis b n k).repr z i) hw
  simpa [wronskianFiberDifferentialLinear,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using hr

end
end Foulkes.MarkedBinary
