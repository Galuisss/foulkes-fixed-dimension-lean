import Foulkes.Plethysm.Blocks
import Foulkes.FixedScale.CauchyRectangular

namespace Foulkes.FixedScale.Plethysm
open scoped BigOperators Classical
open OAI.Problem346.FiniteCharacter Foulkes.Finite Finset MvPolynomial
noncomputable section
variable {r s m v : ℕ}

theorem entry (a : Letter s r v) :
    X a.1 * C (innerWeight r v a.2) =
      monomial (Finsupp.single a.1 1) (monomial (stripExponent a.2.val) (1:ℤ)) := by
  simp [innerWeight,X,mul_comm,C_mul_monomial]

theorem prod_entries (c : Table s r v m) :
    (∏ a : Letter s r v, (X a.1 * C (innerWeight r v a.2)) ^ c.val a) =
      monomial (stripExponent (left c)) (monomial (stripExponent (right c)) (1:ℤ)) := by
  simp only [entry,monomial_pow, one_pow,Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [← monomial_sum_prod,← monomial_sum_one]
  have hl : ∑ a : Letter s r v, Finsupp.single a.1 (c.val a) = stripExponent (left c) := by
    ext i
    simp only [Finsupp.finsetSum_apply,Finsupp.single_apply,stripExponent_apply,left]
    apply sum_congr rfl
    intro a _
    by_cases h : a.1=i <;> simp [h]
  have hr : ∑ a, c.val a • stripExponent a.2.val = stripExponent (right c) := by
    ext i
    simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,stripExponent_apply,right]
  rw [hl,hr]

theorem polynomial (s r v m : ℕ) :
    cauchyPairPolynomial s m (innerWeight r v) =
      ∑ c : Table s r v m, monomial (stripExponent (left c))
        (monomial (stripExponent (right c)) (1:ℤ)) := by
  unfold cauchyPairPolynomial
  rw [completeWeight_eq_sum_piAntidiag,← sum_coe_sort]
  exact sum_congr rfl fun c _ => prod_entries c

theorem bicoeff (m v : ℕ) (l : Fin s → ℕ) (k : Fin r → ℕ) :
    ((cauchyPairPolynomial s m (innerWeight r v)).coeff (stripExponent l)).coeff (stripExponent k) =
      (Nat.card (Matrices m v l k):ℤ) := by
  rw [polynomial,coeff_sum,coeff_sum]
  simp only [Matrices,Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro c _
  simp only [coeff_monomial,stripExponent_inj]
  by_cases h₁ : left c = l <;> by_cases h₂ : right c = k <;>
    simp [h₁,h₂,Ne.symm]

theorem pairing_eq_coeff (m v : ℕ) (l : Fin s → ℕ) (k : Fin r → ℕ) :
    characterPairing (fun g => (youngPermutationRep (Fin m) (Fin s) l).character (outer m v g))
      (fun g => (youngPermutationRep (Grid m v) (Fin r) k).character (inner m v g)) =
    ((((cauchyPairPolynomial s m (innerWeight r v)).coeff (stripExponent l)).coeff (stripExponent k)):ℂ) := by
  rw [permutation_pairing,bicoeff,Int.cast_natCast]

end
end Foulkes.FixedScale.Plethysm
