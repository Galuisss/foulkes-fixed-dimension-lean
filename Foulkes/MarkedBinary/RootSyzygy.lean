import Foulkes.MarkedBinary.RootTesting
import Foulkes.MarkedBinary.RootDifferences

namespace Foulkes.MarkedBinary
open Finset Polynomial
open scoped BigOperators Classical
noncomputable section

namespace RootResidues
variable {b a : ℕ}

theorem testVector_zero (bound : UniversalWronskianSyzygyBound) (hb : a+2 ≤ b)
    (g : Fin b → R b) (hdeg : ∀ i k, (g i).degreeOf k ≤ a)
    (hpair : ∀ i j, (MvPolynomial.X i-MvPolynomial.X j)^3 ∣ g i-g j)
    (hequiv : ∀ (σ : Equiv.Perm (Fin b)) i, MvPolynomial.rename σ (g i) = g (σ i)) :
    testVector g = 0 := by
  have : Nontrivial (Fin b) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have ht (k : Fin (2*b-1)) : ∃ p : R b, rootFieldMap p = testVector g k ∧
      p.IsSymmetric ∧ (p ≠ 0 → ∀ i, p.degreeOf i+2 ≤ a) := by
    have hd : (X^k.val:ℂ[X]).natDegree < 2*Fintype.card (Fin b)-1 := by simp [k.isLt]
    simpa only [testVector,constantInput,Polynomial.map_pow,Polynomial.map_X] using
      weightedFunctional_constant_integral g hdeg hpair hequiv _ hd
  choose p hm hsym hw using ht
  have hwidth (k : Fin (2*b-1)) (i : Fin b) : (p k).degreeOf i ≤ a-2 := by
    by_cases h : p k = 0
    · simp [h]
    have := hw k h i
    omega
  choose φ hφ htest using fun k => chart_lift (p k) (hsym k) (hwidth k)
  have he (k : Fin (2*b-1)) : spec b (φ k) = testVector g k :=
    (congrArg rootFieldMap (htest k)).trans (hm k)
  by_cases ha : 2 ≤ a
  · have hv := vanish_of_specialization (d:=a-2) bound (by omega) (by omega) hφ he
    funext k
    rw [← he,hv,Pi.zero_apply,map_zero,Pi.zero_apply]
  · funext k
    have hz : p k = 0 := by
      by_contra hh
      have := hw k hh (⟨0,by omega⟩ : Fin b)
      omega
    rw [← hm,hz,map_zero,Pi.zero_apply]

private theorem pair_degree {V F : Type} [Fintype V] [Field F] (u : V → F) (i j : V) :
    ((HermiteJets.pairDeletedNodePolynomial u i j)^2).natDegree < 2*Fintype.card V-1 := by
  have h : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [Polynomial.natDegree_pow,HermiteJets.pairDeletedNodePolynomial,
    Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  have hh := card_le_card (erase_subset j ((univ : Finset V).erase i))
  rw [card_erase_of_mem (mem_univ i),card_univ] at hh
  omega

/-- The finite test range includes the square of each polynomial with
two omitted roots. Its residues isolate exactly the two missing labels. -/
theorem eq_of_testVector_zero (g : Fin b → R b) (hg : testVector g = 0)
    (i j : Fin b) : g i = g j := by
  by_cases hij : i=j
  · rw [hij]
  let P := (HermiteJets.pairDeletedNodePolynomial (rootNode : Fin b → K b) i j)^2
  have hd : P.natDegree < 2*b-1 := by
    simpa only [P,Fintype.card_fin] using pair_degree (rootNode : Fin b → K b) i j
  have hz : weightedFunctional g P = 0 := by
    rw [← test_coefficients (2*b-1) _ _ (fun k hk => coeff_eq_zero_of_natDegree_lt (hd.trans_le hk))]
    change ∑ k, testVector g k * P.coeff k.val = 0
    simp [hg]
  unfold P at hz
  rw [weightedFunctional_apply,
    HermiteJets.sum_weighted_doublePoleResidue_pairDeleted rootNode_injective _ hij] at hz
  have hδ : (rootNode i-rootNode j : K b) ≠ 0 :=
    sub_ne_zero.mpr (fun he => hij (rootNode_injective he))
  apply IsFractionRing.injective (R b) (K b)
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ hδ))).resolve_left
    (by norm_num)

end RootResidues

theorem cubic_rigidity_of_syzygy (bound : UniversalWronskianSyzygyBound) :
    CubicRootDifferenceRigidity := by
  intro a b hb g hdeg hpair hequiv
  exact RootResidues.eq_of_testVector_zero g (RootResidues.testVector_zero bound hb g hdeg hpair hequiv)

end
end Foulkes.MarkedBinary
