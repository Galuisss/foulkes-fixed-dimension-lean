import Foulkes.MarkedBinary.SymmetricWidth
import Foulkes.MarkedBinary.RootJetResidues

namespace Foulkes.MarkedBinary.RootResidues

open Polynomial MvPolynomial Finset
open scoped Classical BigOperators
noncomputable section

variable {V : Type*} [Fintype V]

/-- The universal monic polynomial with the labeled roots. -/
def rootPolynomial : Polynomial (RootRing V) :=
  ∏ i : V, (Polynomial.X-Polynomial.C (MvPolynomial.X i))

theorem rootPolynomial_coeff (k : ℕ) (hk : k ≤ Fintype.card V) :
    (rootPolynomial (V:=V)).coeff k =
      (-1 : RootRing V)^(Fintype.card V-k) *
        esymm V ℂ (Fintype.card V-k) := by
  unfold rootPolynomial esymm
  simp_rw [sub_eq_neg_add]
  rw [Fintype.prod_add,Polynomial.finsetSum_coeff]
  have h (t : Finset V) :
      ((∏ i ∈ t, -Polynomial.C (MvPolynomial.X i : RootRing V)) *
          ∏ _ ∈ tᶜ, (Polynomial.X : Polynomial (RootRing V))).coeff k =
        if t.card=Fintype.card V-k then
          (-1 : RootRing V)^(Fintype.card V-k) * (∏ i ∈ t, MvPolynomial.X i)
        else 0 := by
    simp only [Finset.prod_neg,← map_prod,← map_neg,Finset.prod_const,
      Finset.card_compl,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
    have ht := t.card_le_univ
    by_cases h₁ : t.card=Fintype.card V-k
    · simp [h₁,show Fintype.card V-(Fintype.card V-k)=k by omega]
    · simp [h₁,show k ≠ Fintype.card V-t.card by omega]
  simp_rw [h]
  rw [← Finset.sum_filter,← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr ?_ (fun _ _ => rfl)
  ext t
  simp [Finset.mem_powersetCard]

theorem rootPolynomial_coeff_monic :
    (rootPolynomial (V:=V)).coeff (Fintype.card V) = 1 := by
  rw [rootPolynomial_coeff _ le_rfl,Nat.sub_self,pow_zero,one_mul]
  simp [esymm]

theorem rootPolynomial_map :
    (rootPolynomial (V:=V)).map rootFieldMap = HermiteJets.nodePolynomial rootNode := by
  simp [rootPolynomial,HermiteJets.nodePolynomial,Polynomial.map_prod,rootNode]

end
end Foulkes.MarkedBinary.RootResidues
