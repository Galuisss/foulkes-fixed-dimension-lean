module

public import Foulkes.FrameInterpolation.Pairing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Polynomial.Basic

@[expose] public noncomputable section

open scoped BigOperators
open Finset MvPolynomial

namespace Foulkes.FrameInterpolation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : Type*} [Field K]
variable {m : ι → ℕ} {c : ℕ}

/-- Turn a coordinatewise exponent into a monomial index. -/
def exponent (d : ι → ℕ) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm d

omit [DecidableEq ι] in
@[simp] theorem exponent_apply (d : ι → ℕ) (i : ι) : exponent d i = d i := rfl

omit [DecidableEq ι] in
theorem exponent_injective : Function.Injective (exponent (ι := ι)) :=
  Finsupp.equivFunOnFinite.symm.injective

theorem exponent_eq_sum_single (d : ι → ℕ) :
    exponent d = ∑ i, Finsupp.single i (d i) := by
  ext i
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm]

/-- A factor `∑_{q≤mᵢ} yᵢ^q v^(mᵢ−q)/q!` in the frame interpolation weight. -/
def weightFactor (K : Type*) [Field K] (m : ι → ℕ) (i : ι) :
    Polynomial (MvPolynomial ι K) :=
  ∑ q : Fin (m i + 1), Polynomial.monomial (m i - q)
    (monomial (Finsupp.single i q) ((q.val.factorial : K)⁻¹))

/-- The coefficient of `v^(2*c)` in the product of the binary weight factors. -/
def frameWeight (K : Type*) [Field K] (m : ι → ℕ) (c : ℕ) : MvPolynomial ι K :=
  (∏ i, weightFactor K m i).coeff (2 * c)

omit [Fintype ι] in
private theorem prod_polynomial_monomial {R : Type*} [CommSemiring R]
    (s : Finset ι) (d : ι → ℕ) (a : ι → R) :
    ∏ i ∈ s, Polynomial.monomial (d i) (a i) =
      Polynomial.monomial (∑ i ∈ s, d i) (∏ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, prod_insert hi, ih, Polynomial.monomial_mul_monomial]

theorem frameWeight_coeff (d : ι →₀ ℕ) :
    (frameWeight K m c).coeff d =
      if (∀ i, d i ≤ m i) ∧ (∑ i, (m i - d i)) = 2 * c
        then ∏ i, ((d i).factorial : K)⁻¹ else 0 := by
  classical
  let qexp := fun q : ∀ i, Fin (m i + 1) => exponent fun i => (q i : ℕ)
  have hqexp : Function.Injective qexp := by
    intro q r h
    funext i
    exact Fin.ext (congrFun (exponent_injective h) i)
  have hexpand : (∏ i, weightFactor K m i) =
      ∑ q : (∀ i, Fin (m i + 1)), Polynomial.monomial (∑ i, (m i - (q i : ℕ)))
        (monomial (qexp q) (∏ i, (((q i : ℕ).factorial : K)⁻¹))) := by
    unfold weightFactor
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro q _
    dsimp [qexp]
    rw [prod_polynomial_monomial, ← monomial_sum_prod, exponent_eq_sum_single]
  unfold frameWeight
  rw [hexpand]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, MvPolynomial.coeff_sum,
    apply_ite (fun P : MvPolynomial ι K => P.coeff d), AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply, MvPolynomial.coeff_monomial]
  by_cases hd : ∀ i, d i ≤ m i
  · let q : ∀ i, Fin (m i + 1) := fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩
    have hdq : qexp q = d := by ext i; rfl
    have heq (r : ∀ i, Fin (m i + 1)) : qexp r = d ↔ r = q := by
      constructor
      · intro hr
        exact hqexp (hr.trans hdq.symm)
      · rintro rfl
        exact hdq
    simp only [heq]
    rw [Finset.sum_eq_single q]
    · simp [q, hd, eq_comm]
    · intro r _ hr
      simp [hr]
    · simp
  · rw [ite_eq_right (fun h => hd h.1)]
    apply sum_eq_zero
    intro q _
    have hne : d ≠ qexp q := by
      intro he
      apply hd
      intro i
      rw [he]
      exact Nat.le_of_lt_succ (q i).is_lt
    split_ifs <;> simp_all

theorem boxPairing_eq_coeff (α β : BoxDegree m c) :
    boxPairing K α β = (frameWeight K m c *
      monomial (exponent fun i => (α.val i : ℕ)) 1 *
      monomial (exponent fun i => (β.val i : ℕ)) 1).coeff (exponent m) := by
  classical
  let a := exponent fun i => (α.val i : ℕ)
  let b := exponent fun i => (β.val i : ℕ)
  change _ = (frameWeight K m c * monomial a 1 * monomial b 1).coeff _
  rw [mul_assoc, monomial_mul_monomial, one_mul, coeff_mul_monomial', mul_one]
  have hbound : a + b ≤ exponent m ↔ ∀ i, (α.val i : ℕ) + β.val i ≤ m i := by
    show (∀ i, (a + b) i ≤ exponent m i) ↔ _
    simp [a, b]
  by_cases hab : a + b ≤ exponent m
  · rw [ite_eq_left hab, frameWeight_coeff, boxPairing, ite_eq_left (hbound.1 hab)]
    have hsum : (∑ i, (m i - (exponent m - (a + b)) i)) = 2 * c := by
      have hpointwise (i : ι) : m i - (exponent m - (a + b)) i =
          (α.val i : ℕ) + β.val i := by
        have := hbound.1 hab i
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, exponent_apply, a, b]
        omega
      simp_rw [hpointwise, sum_add_distrib, α.property, β.property, two_mul]
    have hbounds : ∀ i, (exponent m - (a + b)) i ≤ m i := by
      intro i
      simp
    rw [ite_eq_left ⟨hbounds, hsum⟩]
    simp only [Finsupp.tsub_apply, Finsupp.add_apply, exponent_apply, a, b, Nat.sub_add_eq]
  · rw [ite_eq_right hab, boxPairing, ite_eq_right (fun h => hab (hbound.2 h))]

end Foulkes.FrameInterpolation
