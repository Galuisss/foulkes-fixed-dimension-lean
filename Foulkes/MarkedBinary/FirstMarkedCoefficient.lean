import Foulkes.MarkedBinary.FactorRestriction

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

private theorem pderiv_factor_linear_coeff {b q : ℕ} (i : Fin b) (h : Fin q) (d : FormIndex q) :
    pderiv (Sum.inr (i,h)) ((formalLinear i).coeff d : FactorPolynomial b q) =
      (X (Sum.inr h) : MvPolynomial (FormLetter q) (FactorPolynomial b q)).coeff d := by
  simp only [formalLinear, coeff_sum, coeff_C_mul, coeff_X, mul_ite, mul_one, mul_zero, map_sum]
  rw [Finset.sum_eq_single_of_mem (Sum.inr h) (mem_univ _)]
  · by_cases hd : Finsupp.single (Sum.inr h : FormLetter q) 1=d
    · simp [hd, factorOccurrence]
    · simp [hd]
  · intro j _ hj
    have hj' : factorOccurrence i j ≠ (Sum.inr (i,h) : FactorVariable b q) := by
      cases j <;> simp_all [factorOccurrence]
    split_ifs <;> simp [pderiv_X_of_ne hj']

/-- Differentiating the split coefficient in a marked factor coordinate
inserts that marker and deletes the corresponding factor. -/
theorem pderiv_formalCoefficients_marker {b q : ℕ} (i : Fin b) (h : Fin q) (d : FormIndex q) :
    pderiv (Sum.inr (i,h)) (formalCoefficients b q d) =
      (X (Sum.inr h) * (∏ j ∈ univ.erase i, formalLinear j)).coeff d := by
  change pderiv (Sum.inr (i,h)) ((∏ j : Fin b, formalLinear j).coeff d) = _
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  simp only [coeff_mul,map_sum,pderiv_mul,pderiv_factor_linear_coeff,
    pderiv_other_factor_coeff i h _ (notMem_erase i univ),mul_zero,add_zero]

end
end Foulkes.MarkedBinary
