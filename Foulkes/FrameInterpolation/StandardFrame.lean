module

public import Foulkes.FrameInterpolation.Weight
public import Mathlib.Algebra.MvPolynomial.Coeff

@[expose] public noncomputable section

open scoped BigOperators
open Finset MvPolynomial

namespace Foulkes.FrameInterpolation

variable {ι σ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
variable [Fintype τ] [DecidableEq τ]
variable {R : Type*} [CommSemiring R]

/-- Collect independent exponents on each row into the exponent on the full grid. -/
def gridExponent (d : ι → σ →₀ ℕ) : (ι × σ) →₀ ℕ :=
  exponent fun q => d q.1 q.2

omit [DecidableEq ι] [DecidableEq σ] in
theorem gridExponent_injective : Function.Injective (gridExponent (ι := ι) (σ := σ)) := by
  intro d e h
  funext i
  ext j
  exact congrArg (fun f : (ι × σ) →₀ ℕ => f (i, j)) h

omit [DecidableEq ι] [DecidableEq σ] in
theorem gridExponent_eq_sum (d : ι → σ →₀ ℕ) :
    gridExponent d = ∑ i, (d i).mapDomain (Prod.mk i) := by
  ext ⟨i, j⟩
  rw [Finsupp.finsetSum_apply]
  symm
  rw [sum_eq_single i]
  · exact Finsupp.mapDomain_apply_of_injective (fun _ _ h => (Prod.mk.inj h).2) _ _
  · intro i' _ hi
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨j', hj⟩
    exact hi (Prod.mk.inj hj).1
  · simp

/-- Coefficients separate across products of polynomials in disjoint rows. -/
theorem coeff_prod_rename_rows (P : ι → MvPolynomial σ R) (d : ι → σ →₀ ℕ) :
    (∏ i, rename (Prod.mk i) (P i)).coeff (gridExponent d) =
      ∏ i, (P i).coeff (d i) := by
  classical
  have hP : (∏ i, rename (Prod.mk i) (P i)) =
      ∏ i, ∑ e ∈ (P i).support, monomial (e.mapDomain (Prod.mk i)) ((P i).coeff e) := by
    apply prod_congr rfl
    intro i _
    conv_lhs => rw [(P i).as_sum]
    simp only [map_sum, rename_monomial]
  rw [hP, prod_univ_sum]
  simp_rw [← monomial_sum_prod, ← gridExponent_eq_sum, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, gridExponent_injective.eq_iff]
  rw [sum_eq_single d]
  · simp
  · intro e _ he
    simp [he]
  · intro hd
    have hb (i : ι) : (d i) ∈ (P i).support ↔ (P i).coeff (d i) ≠ 0 := mem_support_iff
    have hh : ∃ i, (P i).coeff (d i) = 0 := by
      by_contra! hn
      exact hd (Fintype.mem_piFinset.2 fun i => (hb i).2 (hn i))
    obtain ⟨i, hi⟩ := hh
    simpa using prod_eq_zero (mem_univ i) hi

/-- Expand the independent (Z)-arguments at the standard frame. The multinomial
coefficients and the disjoint row coefficients give the complete coefficient. -/
theorem coeff_standardFrame (Q : ι → MvPolynomial σ R) (W : τ → MvPolynomial σ R)
    (γ : τ → ι →₀ ℕ) (d : ι → σ →₀ ℕ) :
    ((C (∏ i, rename (Prod.mk i) (Q i)) *
        ∏ j, rename (Prod.mk j) ((∑ i, rename (Prod.mk i) (W j) • X i :
          MvPolynomial ι (MvPolynomial (ι × σ) R)) ^ (γ j).degree)).coeff
          (gridExponent γ)).coeff (gridExponent d) =
      (∏ j, ((γ j).multinomial : R)) *
        ∏ i, (Q i * ∏ j, (W j) ^ (γ j i)).coeff (d i) := by
  classical
  rw [MvPolynomial.coeff_C_mul, coeff_prod_rename_rows]
  have hcoeff (j : τ) :
      ((∑ i, rename (Prod.mk i) (W j) • X i :
        MvPolynomial ι (MvPolynomial (ι × σ) R)) ^ (γ j).degree).coeff (γ j) =
        ((γ j).multinomial : MvPolynomial (ι × σ) R) *
          ∏ i, rename (Prod.mk i) (W j) ^ (γ j i) := by
    rw [coeff_linearCombination_X_pow_of_fintype, ite_eq_left (show
      (γ j).sum (fun _ n => n) = (γ j).degree by rfl)]
    congr 1
    exact Finsupp.prod_of_support_subset (γ j) (subset_univ _) _ fun _ _ => pow_zero _
  simp only [hcoeff, Finset.prod_mul_distrib]
  rw [mul_left_comm _ (∏ j, _)]
  have hcast : ∏ j, (((γ j).multinomial : ℕ) : MvPolynomial (ι × σ) R) =
      C (∏ j, ((γ j).multinomial : R)) := by simp
  rw [hcast, MvPolynomial.coeff_C_mul, Finset.prod_comm]
  simp_rw [← map_pow, ← map_prod, ← Finset.prod_mul_distrib, ← map_mul]
  rw [coeff_prod_rename_rows]

section Factorials

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [DecidableEq ι] in
theorem multinomial_cast_eq_factorials {d : ι →₀ ℕ} (h : d.degree < p) :
    (d.multinomial : K) = (d.degree.factorial : K) *
      ∏ i, ((d i).factorial : K)⁻¹ := by
  classical
  have hspec := Nat.multinomial_spec univ d
  rw [Finsupp.multinomial_of_support_subset (subset_univ _), ← Finsupp.degree_eq_sum] at hspec
  have hs := congrArg (fun n : ℕ => (n : K)) hspec
  push_cast at hs
  have hne : (∏ i, ((d i).factorial : K)) ≠ 0 := by
    apply prod_ne_zero_iff.2
    intro i _
    apply factorial_ne_zero_of_lt_char
    exact lt_of_le_of_lt (by
      rw [Finsupp.degree_eq_sum]
      exact single_le_sum (f := fun i => d i) (fun j _ => Nat.zero_le (d j)) (mem_univ i)) h
  rw [prod_inv_distrib, ← hs, mul_comm _ (d.multinomial : K), mul_inv_cancel_right₀ hne]

/-- The multidegree factorials multiply the product of independently normalized row
coefficients over the prime characteristic field. -/
theorem coeff_standardFrame_factorials (Q : ι → MvPolynomial σ K) (W : τ → MvPolynomial σ K)
    (γ : τ → ι →₀ ℕ) (d : ι → σ →₀ ℕ) (hγ : ∀ j, (γ j).degree < p) :
    ((C (∏ i, rename (Prod.mk i) (Q i)) *
        ∏ j, rename (Prod.mk j) ((∑ i, rename (Prod.mk i) (W j) • X i :
          MvPolynomial ι (MvPolynomial (ι × σ) K)) ^ (γ j).degree)).coeff
          (gridExponent γ)).coeff (gridExponent d) =
      (∏ j, (((γ j).degree.factorial : ℕ) : K)) *
        ∏ i, (∏ j, (((γ j i).factorial : ℕ) : K)⁻¹) *
          (Q i * ∏ j, (W j) ^ (γ j i)).coeff (d i) := by
  rw [coeff_standardFrame]
  simp_rw [fun j => multinomial_cast_eq_factorials (K := K) (hγ j)]
  rw [prod_mul_distrib, mul_assoc, Finset.prod_comm, prod_mul_distrib]

end Factorials

end Foulkes.FrameInterpolation
