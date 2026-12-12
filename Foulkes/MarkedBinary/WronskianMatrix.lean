import Foulkes.MarkedBinary.ChartSplitting
import Foulkes.MarkedBinary.WronskianLinear

namespace Foulkes.MarkedBinary

open Finset Matrix Polynomial
open scoped BigOperators Classical
noncomputable section

variable {R : Type*} [CommRing R]

/-- The polynomial in the coefficient basis of degree at most b. -/
def coefficientPolynomial {b : ℕ} (x : Fin (b+1) → R) : R[X] :=
  ∑ i : Fin (b+1), monomial i.val (x i)

theorem coeff_coefficientPolynomial {b : ℕ} (x : Fin (b+1) → R) (k : ℕ) :
    (coefficientPolynomial x).coeff k = if h : k < b+1 then x ⟨k,h⟩ else 0 := by
  rw [coefficientPolynomial, finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k,h⟩ : Fin (b+1))]
    · simp
    · intro j _ hj
      rw [coeff_monomial]
      split_ifs with he
      · exact False.elim (hj (Fin.ext he))
      · rfl
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    rw [coeff_monomial]
    split_ifs with he
    · exact False.elim (h (he ▸ j.isLt))
    · rfl

@[simp] theorem coeff_coefficientPolynomial_fin {b : ℕ}
    (x : Fin (b+1) → R) (i : Fin (b+1)) :
    (coefficientPolynomial x).coeff i.val = x i := by
  simp [coeff_coefficientPolynomial, i.isLt]

theorem polynomialWronskian_monomial (p q : ℕ) (x y : R) :
    polynomialWronskian (monomial p x) (monomial q y) =
      monomial (p+q-1) (((q:R)-(p:R))*x*y) := by
  cases p <;> cases q <;>
    simp [polynomialWronskian, monomial_mul_monomial, mul_left_comm, mul_comm, Nat.add_left_comm, Nat.add_comm]
  all_goals first | rw [← map_neg] | rw [← map_sub]
  all_goals congr 1; ring

theorem polynomialWronskian_coefficientPolynomials {b : ℕ} (x y : Fin (b+1) → R) :
    polynomialWronskian (coefficientPolynomial x) (coefficientPolynomial y) =
      ∑ i : Fin (b+1), ∑ j : Fin (b+1), polynomialWronskian (monomial i.val (x i)) (monomial j.val (y j)) := by
  simp only [coefficientPolynomial, polynomialWronskian, map_sum, sum_mul, mul_sum, sum_sub_distrib]
  rw [Finset.sum_comm (f := fun j i => monomial i.val (x i) * (monomial j.val (y j)).derivative),
    Finset.sum_comm (f := fun j i => (monomial i.val (x i)).derivative * monomial j.val (y j))]

theorem polynomialWronskian_coeff_zero_of_high {b k : ℕ} (hk : 2*b-1 ≤ k)
    (x y : Fin (b+1) → R) :
    (polynomialWronskian (coefficientPolynomial x) (coefficientPolynomial y)).coeff k = 0 := by
  rw [polynomialWronskian_coefficientPolynomials, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [polynomialWronskian_monomial,coeff_monomial]
  split_ifs with he
  · have hi := i.isLt
    have hj := j.isLt
    by_cases hb : b = 0
    · have hi' : (i:ℕ) = (j:ℕ) := by omega
      simp [hi']
    · have hi' : (i:ℕ) = (j:ℕ) := by omega
      simp [hi']
  · rfl

/-- The matrix of C ↦ A C′ − A′ C on the fixed coefficient ranges. -/
def wronskianMatrix {b : ℕ} (x : Fin (b+1) → R) : Matrix (Fin (2*b-1)) (Fin (b+1)) R :=
  Matrix.of (fun k j =>
    (polynomialWronskian (coefficientPolynomial x) (monomial j.val (1 : R))).coeff k.val)

theorem wronskianMatrix_mulVec {b : ℕ} (x y : Fin (b+1) → R) (k : Fin (2*b-1)) :
    (wronskianMatrix x *ᵥ y) k =
      (polynomialWronskian (coefficientPolynomial x) (coefficientPolynomial y)).coeff k.val := by
  rw [polynomialWronskian_coefficientPolynomials,finsetSum_coeff]
  simp only [wronskianMatrix,mulVec,dotProduct,of_apply]
  have he (j : Fin (b+1)) :
      polynomialWronskian (coefficientPolynomial x) (monomial j.val (1:R)) =
        ∑ i : Fin (b+1), polynomialWronskian (monomial i.val (x i)) (monomial j.val (1:R)) := by
    simp only [coefficientPolynomial, polynomialWronskian,map_sum,sum_mul,sum_sub_distrib]
  simp only [he, finsetSum_coeff]
  simp_rw [sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [polynomialWronskian_monomial, coeff_monomial, mul_one]
  split <;> simp [mul_assoc]

theorem wronskianMatrix_mulVec_self {b : ℕ} (x : Fin (b+1) → R) :
    wronskianMatrix x *ᵥ x = 0 := by
  ext k
  simp [wronskianMatrix_mulVec,polynomialWronskian_self]

theorem coefficientPolynomial_map {S : Type*} [CommRing S] (f : R →+* S) {b : ℕ}
    (x : Fin (b+1) → R) :
    (coefficientPolynomial x).map f = coefficientPolynomial (f ∘ x) := by
  simp only [coefficientPolynomial, Polynomial.map_sum, Polynomial.map_monomial, Function.comp_apply]

theorem wronskianMatrix_map {S : Type*} [CommRing S] {b : ℕ} (f : R →+* S)
    (x : Fin (b+1) → R) :
    (wronskianMatrix x).map f = wronskianMatrix (f ∘ x) := by
  ext k j
  simp only [wronskianMatrix, Matrix.map_apply, Matrix.of_apply, ← Polynomial.coeff_map]
  congr 1
  simp [polynomialWronskian, coefficientPolynomial_map, ← Polynomial.derivative_map]

variable {K : Type*} [Field K] [CharZero K]

theorem wronskianMatrix_mulVec_eq_zero_iff {b : ℕ} {x y : Fin (b+1) → K} (hx : x ≠ 0) :
    wronskianMatrix x *ᵥ y = 0 ↔ ∃ c : K, y = c • x := by
  have hA : coefficientPolynomial x ≠ 0 := by
    intro h
    apply hx
    funext i
    simpa using congrArg (fun p : K[X] => p.coeff i.val) h
  constructor
  · intro hy
    have he : polynomialWronskian (coefficientPolynomial x) (coefficientPolynomial y) = 0 := by
      ext k
      rw [coeff_zero]
      by_cases hk : k < 2*b-1
      · rw [← wronskianMatrix_mulVec x y ⟨k,hk⟩,hy]
        rfl
      · exact polynomialWronskian_coeff_zero_of_high (Nat.le_of_not_gt hk) x y
    obtain ⟨c,hc⟩ := (polynomialWronskian_eq_zero_iff hA).mp he
    refine ⟨c,?_⟩
    funext i
    simpa [coeff_C_mul] using congrArg (fun p : K[X] => p.coeff i.val) hc
  · rintro ⟨c,rfl⟩
    rw [Matrix.mulVec_smul, wronskianMatrix_mulVec_self, smul_zero]

/-- Deleting any coefficient column that is nonzero at the given binary form
leaves an injective matrix. -/
theorem wronskianMatrix_deleted_injective {b : ℕ} (x : Fin (b+1) → K)
    (v : Fin (b+1)) (hx : x v ≠ 0) :
    Function.Injective ((wronskianMatrix x).submatrix id v.succAbove).toLin' := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot.mpr
  intro y₁ y₂ hy
  let z : Fin (b+1) → K := v.insertNth (α:=fun _ => K) 0 (y₁-y₂)
  have hzv : z v = 0 := by simp [z]
  have hzj (j : Fin b) : z (v.succAbove j) = (y₁-y₂) j := by simp [z]
  have hz : wronskianMatrix x *ᵥ z = 0 := by
    ext k
    simp only [mulVec,dotProduct]
    rw [Fin.sum_univ_succAbove _ v]
    simp only [hzv,mul_zero,zero_add,hzj]
    have he := congrFun hy k
    simp only [Matrix.toLin'_apply',Matrix.mulVecLin_apply,mulVec,dotProduct,submatrix,of_apply,id_eq] at he
    simpa only [Pi.sub_apply,mul_sub,sum_sub_distrib,Pi.zero_apply] using sub_eq_zero.mpr he
  obtain ⟨c,hc⟩ := (wronskianMatrix_mulVec_eq_zero_iff (fun h => hx (congrFun h v))).mp hz
  have hc₀ : c = 0 := (mul_eq_zero.mp (show c * x v = 0 from (congrFun hc v).symm.trans hzv)).resolve_right hx
  funext j
  have he := congrFun hc (v.succAbove j)
  simpa [hc₀,hzj,sub_eq_zero] using he

/-- The universal Wronskian matrix over the polynomial coefficient ring. -/
def universalWronskian (K : Type*) [CommRing K] (b : ℕ) :
    Matrix (Fin (2*b-1)) (Fin (b+1)) (MvPolynomial (Fin (b+1)) K) :=
  wronskianMatrix MvPolynomial.X

open AffineCech in
theorem universalWronskian_chart_deleted_split [IsAlgClosed K] {b n : ℕ}
    (t : Fin n → Fin (b+1)) (v : Fin (b+1)) (hv : v ∈ Set.range t) :
    ∃ W : Matrix (Fin b) (Fin (2*b-1)) (ChartRing t K),
      W * (((universalWronskian K b).submatrix id v.succAbove).map (inChart t)) = 1 := by
  apply exists_chart_leftInverse t v hv
  intro x hx
  have he : (((universalWronskian K b).submatrix id v.succAbove).map (MvPolynomial.aeval x)) =
      (wronskianMatrix x).submatrix id v.succAbove := by
    change ((universalWronskian K b).map (MvPolynomial.aeval x).toRingHom).submatrix id v.succAbove = _
    rw [universalWronskian, wronskianMatrix_map]
    simp [Function.comp_def]
  rw [he]
  exact wronskianMatrix_deleted_injective x v hx


end
end Foulkes.MarkedBinary
