import Foulkes.MarkedBinary.RootResidueDenominators
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

namespace Foulkes.MarkedBinary.RootResidues

open Finset MvPolynomial
open scoped BigOperators Classical
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

omit [Fintype V] in
theorem degreeOf_rootDifference {i j : V} (hij : i ≠ j) (k : V) :
    (X i-X j : RootRing V).degreeOf k = if k=i ∨ k=j then 1 else 0 := by
  have hdegree : ∀ u v : V, u ≠ v → (X u-X v : RootRing V).degreeOf u = 1 := by
    intro u v huv
    apply Nat.le_antisymm
    · have hb := degreeOf_add_le u (X u : RootRing V) (-X v)
      simpa [← sub_eq_add_neg,degreeOf_neg,degreeOf_X_of_ne huv] using hb
    · have hn : (Finsupp.single u 1 : V →₀ ℕ) ≠ Finsupp.single v 1 :=
        fun h => huv (Finsupp.single_left_injective (by decide : (1:ℕ) ≠ 0) h)
      have hm : Finsupp.single u 1 ∈ (X u-X v : RootRing V).support := by
        apply mem_support_iff.mpr
        simp [X,coeff_monomial,hn.symm]
      simpa using monomial_le_degreeOf u hm
  by_cases hki : k=i
  · subst k
    simp [hdegree i j hij]
  by_cases hkj : k=j
  · subst k
    rw [show (X i-X j : RootRing V) = -(X j-X i) by ring,degreeOf_neg,hdegree j i hij.symm]
    simp
  · have hb := degreeOf_add_le k (X i : RootRing V) (-X j)
    have hb' : (X i-X j : RootRing V).degreeOf k ≤ 0 := by
      simpa [← sub_eq_add_neg,degreeOf_neg,degreeOf_X_of_ne hki, degreeOf_X_of_ne hkj] using hb
    simp [Nat.eq_zero_of_le_zero hb',hki,hkj]

theorem degreeOf_denominator_of_ne (i k : V) (hik : i ≠ k) :
    (denominator i).degreeOf k = 3 := by
  rw [denominator,degreeOf_prod_eq (n:=k) _ _ (fun j _ =>
    pow_ne_zero _ (rootDifference_prime j.property.symm).ne_zero)]
  rw [Finset.sum_eq_single (⟨k,hik.symm⟩ : {j : V // j ≠ i})]
  · rw [degreeOf_pow_eq _ _ _ (rootDifference_prime hik).ne_zero,
      degreeOf_rootDifference hik]
    simp
  · intro j _ hj
    have hj' : k ≠ j.val := fun h => hj (Subtype.ext h.symm)
    rw [degreeOf_pow_eq _ _ _ (rootDifference_prime j.property.symm).ne_zero,
      degreeOf_rootDifference j.property.symm]
    simp [hik.symm,hj']
  · simp

omit [Fintype V] [LinearOrder V] in
private theorem degreeOf_sub_le {P Q : RootRing V} (i : V) :
    (P-Q).degreeOf i ≤ max (P.degreeOf i) (Q.degreeOf i) := by
  simpa [← sub_eq_add_neg,degreeOf_neg] using degreeOf_add_le i P (-Q)

/-- At a specified root, degree drops by two after one subtracts the
common root weight before forming the residue numerator. -/
theorem weightedNumerator_degree_bound {a : ℕ} (g P Q : V → RootRing V) (F : RootRing V)
    (k : V) (hF : F ≠ 0)
    (hQ : ∀ i, commonDenominator = denominator i * Q i)
    (hzero : (∑ i, P i * Q i) = 0)
    (hweighted : commonDenominator * F = ∑ i, g i * (P i * Q i))
    (hg : ∀ i, (g i).degreeOf k ≤ a) (hP : ∀ i ≠ k, (P i).degreeOf k ≤ 1)
    (hk : ∃ i, i ≠ k) : F.degreeOf k + 2 ≤ a := by
  let D := (commonDenominator : RootRing V).degreeOf k
  have hQi (i : V) : Q i ≠ 0 := by
    intro hz
    exact commonDenominator_ne_zero (by rw [hQ i,hz,mul_zero])
  have hDi (i : V) (hi : i ≠ k) : D = 3 + (Q i).degreeOf k := by
    change (commonDenominator : RootRing V).degreeOf k = _
    rw [hQ i,degreeOf_mul_eq (denominator_ne_zero i) (hQi i),degreeOf_denominator_of_ne i k hi]
  have hD : 2 ≤ D := by obtain ⟨i,hi⟩ := hk; rw [hDi i hi]; omega
  have he : commonDenominator * F = ∑ i, (g i-g k)*(P i*Q i) := by
    simpa only [sub_mul,sum_sub_distrib,← mul_sum,hzero,mul_zero,sub_zero] using hweighted
  rw [← sum_erase_add _ _ (mem_univ k),sub_self,zero_mul,add_zero] at he
  have hdeg : (commonDenominator * F).degreeOf k ≤ a+D-2 := by
    rw [he]
    refine (degreeOf_sum_le k _ _).trans (Finset.sup_le ?_)
    intro i hi
    have hi' := (mem_erase.mp hi).1
    have h₁ := degreeOf_mul_le k (g i-g k) (P i*Q i)
    have h₂ := degreeOf_mul_le k (P i) (Q i)
    have h₃ := (degreeOf_sub_le (P:=g i) (Q:=g k) k).trans (max_le (hg i) (hg k))
    have h₄ := hP i hi'
    have h₅ := hDi i hi'
    omega
  rw [degreeOf_mul_eq commonDenominator_ne_zero hF] at hdeg
  change D+F.degreeOf k ≤ a+D-2 at hdeg
  omega

end
end Foulkes.MarkedBinary.RootResidues
