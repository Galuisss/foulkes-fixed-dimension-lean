import Foulkes.MarkedBinary.ThreeTermHomotopy
import Foulkes.MarkedBinary.GradedTensorExactness
import Mathlib.LinearAlgebra.Basis.Prod

namespace Foulkes.MarkedBinary

open Module Matrix
open scoped Classical
noncomputable section

variable {K : Type} [Field K]

abbrev WronskianInput (K : Type) (b : ℕ) := Fin (b+1) → K
abbrev WronskianOutput (K : Type) (b : ℕ) := Fin (2*b-1) → K
abbrev WronskianChain (K : Type) (b : ℕ) :=
  ThreeTermSpace K (WronskianInput K b) (WronskianOutput K b)

namespace ThreeTermSpace

variable {U V : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- The grading operator on the three successive terms of the complex. -/
def grading : Module.End K (ThreeTermSpace K U V) where
  toFun x := (0,x.2.1,(2:K)*x.2.2)
  map_add' x y := by simp [mul_add]
  map_smul' c x := by simp [smul_eq_mul]; ring

theorem grading_commutes_parity :
    Commute (grading : Module.End K (ThreeTermSpace K U V)) parity := by
  apply LinearMap.ext
  intro x
  rfl

theorem grading_differential (A : K →ₗ[K] U) (J : U →ₗ[K] V) :
    grading * differential A J - differential A J * grading = - differential A J := by
  apply LinearMap.ext
  rintro ⟨v,u,c⟩
  change ((0:V),A c,2*(0:K)) - (J u,A ((2:K)*c),0) = (-J u,-A c,-(0:K))
  rw [show (2:K)*c = c+c by ring,map_add]
  simp

theorem grading_reverse (L : U →ₗ[K] K) (H : V →ₗ[K] U) :
    grading * reverse L H - reverse L H * grading = reverse L H := by
  apply LinearMap.ext
  rintro ⟨v,u,c⟩
  change ((0:V),H v,2*L u) - (0,H 0,L u) = (0,H v,L u)
  simp; ring

theorem projection_mul_grading (J : U →ₗ[K] V) (H : V →ₗ[K] U) :
    projection J H * grading = 0 := by
  apply LinearMap.ext
  intro x
  change ((0:V)-J (H 0),(0:U),(0:K)) = 0
  simp

variable {I O : Type}

def threeTermBasis (bU : Basis I K U) (bV : Basis O K V) :
    Basis (O ⊕ I ⊕ Unit) K (ThreeTermSpace K U V) :=
  bV.prod (bU.prod (Basis.singleton Unit K))

def basisLetterDegree : (O ⊕ I ⊕ Unit) → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

theorem parity_threeTermBasis (bU : Basis I K U) (bV : Basis O K V) (i : O ⊕ I ⊕ Unit) :
    parity (threeTermBasis bU bV i) = (-1:K)^(basisLetterDegree i).val • threeTermBasis bU bV i := by
  rcases i with i | i | i <;> simp [threeTermBasis,basisLetterDegree,parity]

theorem grading_eq_letterDegreeOperator (bU : Basis I K U) (bV : Basis O K V) :
    grading = letterDegreeOperator (threeTermBasis bU bV) basisLetterDegree := by
  apply (threeTermBasis bU bV).ext
  intro i
  rw [letterDegreeOperator_apply]
  rcases i with i | i | i <;> simp [threeTermBasis,basisLetterDegree,grading]

end ThreeTermSpace

open ThreeTermSpace

/-- The alternating graded piece of the universal Wronskian complex. -/
abbrev WronskianTensorSpace (K : Type) [Field K] [Invertible (2 : K)] (b n k : ℕ) :=
  tensorChainDegree (K:=K) (M:=WronskianChain K b) parity grading n k

def wronskianChainDifferential {b : ℕ} (x : WronskianInput K b) : Module.End K (WronskianChain K b) :=
  differential (coefficientLine x) (wronskianMatrix x).toLin'

theorem wronskianChainDifferential_squared {b : ℕ} (x : WronskianInput K b)
    (y : WronskianChain K b) :
    wronskianChainDifferential x (wronskianChainDifferential x y) = 0 := by
  apply differential_squared_zero
  intro c
  change wronskianMatrix x *ᵥ (c • x) = 0
  rw [Matrix.mulVec_smul,wronskianMatrix_mulVec_self,smul_zero]

variable [Invertible (2 : K)]

def wronskianTensorDifferential {b : ℕ} (x : WronskianInput K b) (n k : ℕ) :
    WronskianTensorSpace K b n (k+1) →ₗ[K] WronskianTensorSpace K b n k :=
  ((tensorPowerOddSum parity (wronskianChainDifferential x) (n+1)).comp
    (WronskianTensorSpace K b n (k+1)).subtype).codRestrict _
    (by
      intro y
      have hgrade := grading_differential (coefficientLine x) (wronskianMatrix x).toLin'
      exact tensorOddSum_mem_tensorChainDegree
        (K:=K) (M:=WronskianChain K b) parity grading (wronskianChainDifferential x)
        parity_involution (differential_odd _ _) grading_commutes_parity
        (by
          have hs : ((-1:K) • wronskianChainDifferential x) = -wronskianChainDifferential x := by
            apply LinearMap.ext
            intro u
            simp
          rw [hs]
          exact hgrade) n k y.property)

theorem wronskianTensorDifferential_squared {b : ℕ} (x : WronskianInput K b) (n k : ℕ) :
    (wronskianTensorDifferential x n k).comp (wronskianTensorDifferential x n (k+1)) = 0 := by
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  exact DFunLike.congr_fun (tensorPowerOddSum_squared_zero parity _
    (differential_odd _ _) (wronskianChainDifferential_squared x) (n+1)) y.val

variable [CharZero K]

theorem wronskianTensorSpace_eq_zero_of_large_degree {b n k : ℕ} (hk : n+2 < k)
    (x : WronskianTensorSpace K b n k) : x = 0 := by
  have hx := (mem_tensorChainDegree parity grading n k x.val).mp x.property
  let bU := Pi.basisFun K (Fin (b+1))
  let bV := Pi.basisFun K (Fin (2*b-1))
  let B := threeTermBasis bU bV
  have he : grading = letterDegreeOperator B basisLetterDegree :=
    grading_eq_letterDegreeOperator bU bV
  rw [he] at hx
  apply Subtype.ext
  exact tensorWordDegree_alternating_eq_zero parity B basisLetterDegree
    (parity_threeTermBasis bU bV)
    (by intro i j hi hj; rcases i with i|i|i <;> rcases j with j|j|j <;> simp [basisLetterDegree] at hi hj ⊢)
    hk hx.1 (tensorWordDegree_of_eigen B basisLetterDegree hx.2)

/-- Positive degrees in a nonzero Wronskian fiber are exact. -/
theorem wronskianTensorDifferential_exact {b n k : ℕ} (x : WronskianInput K b) (hx : x ≠ 0)
    (y : WronskianTensorSpace K b n (k+1)) (hy : wronskianTensorDifferential x n k y=0) :
    ∃ z : WronskianTensorSpace K b n (k+2), wronskianTensorDifferential x n (k+1) z = y := by
  obtain ⟨L,H,hL,hH⟩ := wronskian_threeTerm_split x hx
  let J := (wronskianMatrix x).toLin'
  let A := coefficientLine x
  have hA (c : K) : J (A c) = 0 := by
    change wronskianMatrix x *ᵥ (c • x) = 0
    rw [Matrix.mulVec_smul,wronskianMatrix_mulVec_self,smul_zero]
  have hzero : tensorPowerMap (projection J H) (n+1) y.val = 0 :=
    tensorChainDegree_pos_projection_zero parity grading _ (projection_mul_grading J H)
      n (k+1) (by omega) y.property
  have hclosed : tensorPowerOddSum parity (wronskianChainDifferential x) (n+1) y.val = 0 := by
    exact congrArg Subtype.val hy
  obtain ⟨z,hz,hDz⟩ := tensorChainDegree_lift parity grading (wronskianChainDifferential x)
    (reverse L H) (projection J H) parity_involution (differential_odd _ _) (reverse_odd _ _)
    (wronskianChainDifferential_squared x) (projection_idempotent A J L H hA hH)
    (differential_reverse A J L H hL hH) grading_commutes_parity
    (grading_differential A J) (grading_reverse L H) n (k+1) y.val y.property hclosed hzero
  exact ⟨⟨z,hz⟩,Subtype.ext hDz⟩

/-- The last differential on the Wronskian fiber has zero kernel. -/
theorem wronskianTensorDifferential_top_injective {b n : ℕ} (x : WronskianInput K b) (hx : x ≠ 0) :
    Function.Injective (wronskianTensorDifferential x n (n+1)) := by
  have hker : LinearMap.ker (wronskianTensorDifferential x n (n+1)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨z,hz⟩ := wronskianTensorDifferential_exact x hx y hy
    rw [wronskianTensorSpace_eq_zero_of_large_degree (by omega) z,map_zero] at hz
    exact hz.symm
  rw [LinearMap.ker_eq_bot'] at hker
  intro y z hy
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub,hy,sub_self]

end
end Foulkes.MarkedBinary
