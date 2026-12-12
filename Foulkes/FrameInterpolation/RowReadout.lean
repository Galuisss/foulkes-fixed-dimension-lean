module

public import Foulkes.FrameInterpolation.Row

@[expose] public noncomputable section

open scoped BigOperators
open Finset Matrix MvPolynomial

namespace Foulkes.FrameInterpolation

variable {ι χ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype χ] [DecidableEq χ]
variable [Fintype τ] [DecidableEq τ]
variable {K : Type*} [Field K]
variable {m : ι → ℕ} {c l p : ℕ} {A : ι → τ → K}

/-- (X)-exponents in a row with (Z)-degree at most `c` and degree difference `c-l`. -/
abbrev RowXIndex (χ : Type*) [Fintype χ] (c l : ℕ) :=
  Σ j : Fin (c + 1), DegreeIndex χ (l - c + (j : ℕ))

abbrev RowIndex (χ τ : Type*) [Fintype χ] [Fintype τ] (c l : ℕ) :=
  Σ q : RowXIndex χ c l, DegreeIndex τ (q.1 : ℕ)

def rowXExponent (q : RowXIndex χ c l) : χ →₀ ℕ := boxExponent q.2

omit [DecidableEq χ] in
private theorem rowXExponent_injective : Function.Injective (rowXExponent (χ := χ) (c := c) (l := l)) := by
  rintro ⟨j, d⟩ ⟨k, e⟩ h
  have hdeg := congrArg Finsupp.degree h
  simp only [rowXExponent, degree_boxExponent] at hdeg
  have hjk : j = k := Fin.ext (by omega)
  subst k
  exact congrArg (Sigma.mk j) (boxExponent_injective h)

def rowFactorial (β : DegreeIndex τ j) : K :=
  ∏ k, (((β.val k : ℕ).factorial : K)⁻¹)

omit [Fintype ι] [DecidableEq ι] [Fintype χ] [DecidableEq χ] in
private theorem sumAlgEquiv_rename_inl (P : MvPolynomial χ K) :
    sumAlgEquiv K χ ι (rename Sum.inl P) = MvPolynomial.map C P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X P k hP => simp [hP]

omit [Fintype ι] [DecidableEq ι] [Fintype χ] [DecidableEq χ] in
private theorem sumAlgEquiv_rename_inr (F : MvPolynomial ι K) :
    sumAlgEquiv K χ ι (rename Sum.inr F) = C F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F i hF => simp [hF]

omit [Fintype ι] [DecidableEq ι] in
/-- A product entirely in the auxiliary variables contributes no row coefficient
when the (X)-degree is positive. -/
theorem rowXCoefficient_zero_of_no_X (hlt : c < l) (P : MvPolynomial ι K)
    (q : RowXIndex χ c l) :
    (sumAlgEquiv K χ ι (rename Sum.inr P)).coeff (rowXExponent q) = 0 := by
  have hq : rowXExponent q ≠ 0 := by
    intro h
    have hd := congrArg Finsupp.degree h
    simp only [rowXExponent, degree_boxExponent, map_zero] at hd
    omega
  rw [sumAlgEquiv_rename_inr, MvPolynomial.coeff_C, ite_eq_right (Ne.symm hq)]

/-- Read a row coefficient by applying the (y)-moment to each prescribed (X)-coefficient
and dividing by the multi-index factorial of (Z). -/
def rowReadout (m : ι → ℕ) (c l : ℕ) (A : ι → τ → K) :
    MvPolynomial (χ ⊕ ι) K →ₗ[K] (RowIndex χ τ c l → K) where
  toFun P q := rowFactorial q.2 *
    (frameWeight K m c * (sumAlgEquiv K χ ι P).coeff (rowXExponent q.1) *
      columnSubstitution A (monomial (boxExponent q.2) 1)).coeff (exponent m)
  map_add' P Q := by
    funext q
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add, add_mul, Pi.add_apply]
  map_smul' r P := by
    funext q
    simp only [map_smul, MvPolynomial.coeff_smul, mul_smul_comm, smul_mul_assoc,
      RingHom.id_apply, Pi.smul_apply]

variable [Fact p.Prime] [CharP K p]

/-- The full row readout is onto, with a source form of degree `c+l` for each choice
of coefficients in the target row. -/
theorem exists_rowReadout_eq (hl : c ≤ l) (hc : c < p) (hm : ∀ i, m i < p)
    (hsize : 2 * c ≤ ∑ i, m i) (hcong : (∑ i, m i) ≡ 2 * c [MOD p])
    (hspan : ∀ j ≤ c, ColumnsSpanAfter A m j)
    (target : RowIndex χ τ c l → K) :
    ∃ P : MvPolynomial (χ ⊕ ι) K, P.IsHomogeneous (c + l) ∧ rowReadout m c l A P = target := by
  classical
  have hj (q : RowXIndex χ c l) : (q.1 : ℕ) ≤ c := Nat.le_of_lt_succ q.1.is_lt
  have hfactor (q : RowIndex χ τ c l) : (rowFactorial q.2 : K) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2
    intro k _
    exact inv_ne_zero (factorial_ne_zero_of_lt_char
      ((Nat.le_of_lt_succ (q.2.val k).is_lt).trans_lt ((hj q.1).trans_lt hc)))
  have hex (q : RowXIndex χ c l) : ∃ f : BoxDegree m (2 * c - (q.1 : ℕ)) → K,
      (rowPairing m c (q.1 : ℕ) A).vecMul f =
        fun β => (rowFactorial β)⁻¹ * target ⟨q, β⟩ :=
    rowPairing_vecMul_surjective hc hm hsize hcong (hj q) (hspan q.1 (hj q)) _
  choose f hf using hex
  let F := fun q => boxPolynomial (f q)
  let P := ∑ q : RowXIndex χ c l,
    rename Sum.inl (monomial (rowXExponent q) 1) * rename Sum.inr (F q)
  have hhom : P.IsHomogeneous (c + l) := by
    apply IsHomogeneous.sum
    intro q _
    have hx : (monomial (rowXExponent q) (1 : K)).IsHomogeneous (l - c + q.1) :=
      isHomogeneous_monomial _ (degree_boxExponent q.2)
    have hy : (F q).IsHomogeneous (2 * c - (q.1 : ℕ)) := boxPolynomial_isHomogeneous _
    have hd : l - c + q.1 + (2 * c - q.1) = c + l := by have := hj q; omega
    exact hd ▸ hx.rename_isHomogeneous.mul hy.rename_isHomogeneous
  have hcoeff (q : RowXIndex χ c l) :
      (sumAlgEquiv K χ ι P).coeff (rowXExponent q) = F q := by
    simp only [P, map_sum, map_mul, sumAlgEquiv_rename_inl, sumAlgEquiv_rename_inr,
      MvPolynomial.map_monomial, map_one, mul_comm _ (C (F _)), C_mul_monomial, mul_one,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, rowXExponent_injective.eq_iff]
    rw [sum_eq_single q]
    · simp
    · intro z _ hz
      simp [hz]
    · simp
  refine ⟨P, hhom, ?_⟩
  funext q
  change rowFactorial q.2 * (frameWeight K m c * (sumAlgEquiv K χ ι P).coeff (rowXExponent q.1) *
    columnSubstitution A (monomial (boxExponent q.2) 1)).coeff (exponent m) = _
  rw [hcoeff]
  have hmoment :
      (frameWeight K m c * F q.1 * columnSubstitution A (monomial (boxExponent q.2) 1)).coeff
        (exponent m) = (rowPairing m c q.1.1 A).vecMul (f q.1) q.2 := by
    simp only [F, boxPolynomial, Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul,
      MvPolynomial.coeff_sum]
    apply sum_congr rfl
    intro α _
    let a := f q.1 α
    have hmon : monomial (boxExponent α) a = C a * monomial (boxExponent α) 1 := by
      rw [C_mul_monomial, mul_one]
    unfold rowPairing
    change (frameWeight K m c * monomial (boxExponent α) a * _).coeff _ = a * _
    rw [hmon, mul_left_comm, mul_assoc (C a), MvPolynomial.coeff_C_mul]
  rw [hmoment, hf, ← mul_assoc, mul_inv_cancel₀ (hfactor q), one_mul]

end Foulkes.FrameInterpolation
