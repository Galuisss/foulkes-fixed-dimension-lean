import Foulkes.MarkedBinary.RootJetResidues
import Foulkes.MarkedBinary.JetResidueMaps
import Foulkes.MarkedBinary.SymmetricWidth

namespace Foulkes.MarkedBinary.RootResidues

open Polynomial Finset
open scoped BigOperators Classical
noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- The weighted Hermite-residue functional in the fraction field of the
root coordinate ring. -/
def weightedFunctional (g : V → RootRing V) : (RootField V)[X] →ₗ[RootField V] RootField V :=
  ∑ i, rootFieldMap (g i) • HermiteJets.doublePoleResidueLinear rootNode i

omit [LinearOrder V] in
@[simp] theorem weightedFunctional_apply (g : V → RootRing V) (P : (RootField V)[X]) :
    weightedFunctional g P = ∑ i, rootFieldMap (g i)*HermiteJets.doublePoleResidue rootNode P i := by
  simp only [weightedFunctional,LinearMap.sum_apply,LinearMap.smul_apply,
    HermiteJets.doublePoleResidueLinear_apply,smul_eq_mul]

omit [LinearOrder V] in
theorem weightedFunctional_wronskian (g : V → RootRing V) (C₀ : (RootField V)[X]) :
    weightedFunctional g (polynomialWronskian (HermiteJets.nodePolynomial rootNode) C₀) = 0 := by
  rw [weightedFunctional_apply]
  exact Finset.sum_eq_zero (fun i _ => by
    rw [HermiteJets.doublePoleResidue_wronskian (rootNode : V → RootField V) rootNode_injective,mul_zero])

/-- Vanishing of the weighted functional forces all root weights to agree. -/
theorem rootWeights_eq_of_weightedFunctional_zero (g : V → RootRing V)
    (hg : weightedFunctional g = 0) (i j : V) : g i = g j := by
  by_cases hij : i=j
  · simp [hij]
  have he := DFunLike.congr_fun hg ((HermiteJets.pairDeletedNodePolynomial rootNode i j)^2)
  simp only [weightedFunctional_apply,LinearMap.zero_apply,
    HermiteJets.sum_weighted_doublePoleResidue_pairDeleted rootNode_injective _ hij] at he
  have hδ : (rootNode i-rootNode j : RootField V) ≠ 0 :=
    sub_ne_zero.mpr (fun he => hij (rootNode_injective he))
  apply IsFractionRing.injective (RootRing V) (RootField V)
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (pow_ne_zero _ hδ))).resolve_left (by norm_num)

def constantInput (P : ℂ[X]) : (RootField V)[X] := P.map (algebraMap ℂ _)

omit [Fintype V] [LinearOrder V] in
private theorem constantInput_eq (P : ℂ[X]) :
    (constantInput P : (RootField V)[X]) = (P.map MvPolynomial.C).map rootFieldMap := by
  rw [Polynomial.map_map]
  rfl

private theorem weightedFunctional_constant_polynomial (g : V → RootRing V) (P : ℂ[X]) :
    weightedFunctional g (constantInput P) = ∑ i, rootFieldMap (g i) *
      (rootFieldMap (residueNumerator (P.map MvPolynomial.C) i) / rootFieldMap (denominator i)) := by
  rw [constantInput_eq,weightedFunctional_apply]
  simp_rw [doublePoleResidue_rootNode]

private theorem weightedFunctional_unweighted_sum [Nonempty V] {P : ℂ[X]}
    (hP : P.natDegree < 2*Fintype.card V-1) :
    (∑ i : V, rootFieldMap (residueNumerator (P.map MvPolynomial.C) i) / rootFieldMap (denominator i)) = 0 := by
  simp_rw [← doublePoleResidue_rootNode,← constantInput_eq]
  exact HermiteJets.sum_doublePoleResidue_eq_zero (rootNode : V → RootField V) rootNode_injective
    (constantInput P) (Polynomial.natDegree_map_le.trans_lt hP)

private def fieldRename (σ : Equiv.Perm V) : RootField V ≃ₐ[ℂ] RootField V :=
  IsFractionRing.algEquivOfAlgEquiv (MvPolynomial.renameEquiv ℂ σ)

omit [Fintype V] [LinearOrder V] in
private theorem fieldRename_map (σ : Equiv.Perm V) (F : RootRing V) :
    fieldRename σ (rootFieldMap F) = rootFieldMap (MvPolynomial.rename σ F) :=
  IsFractionRing.algEquivOfAlgEquiv_algebraMap _ _

omit [Fintype V] [LinearOrder V] in
private theorem fieldRename_constantInput (σ : Equiv.Perm V) (P : ℂ[X]) :
    (constantInput (V:=V) P).map (fieldRename σ).toRingHom = constantInput P := by
  unfold constantInput
  rw [Polynomial.map_map]
  congr 1
  ext c
  exact (fieldRename σ).commutes c

omit [LinearOrder V] in
theorem weightedFunctional_constant_fixed (g : V → RootRing V)
    (hg : ∀ (σ : Equiv.Perm V) i, MvPolynomial.rename σ (g i) = g (σ i)) (P : ℂ[X])
    (σ : Equiv.Perm V) :
    fieldRename σ (weightedFunctional g (constantInput P)) = weightedFunctional g (constantInput P) := by
  rw [weightedFunctional_apply,map_sum]
  have he : ((fieldRename σ).toRingHom ∘ (rootNode : V → RootField V)) = rootNode ∘ σ := by
    funext i
    change fieldRename σ (rootFieldMap (MvPolynomial.X i)) = rootFieldMap (MvPolynomial.X (σ i))
    rw [fieldRename_map,MvPolynomial.rename_X]
  have hf (i : V) : fieldRename σ
      (rootFieldMap (g i) * HermiteJets.doublePoleResidue rootNode (constantInput P) i) =
      rootFieldMap (g (σ i)) * HermiteJets.doublePoleResidue rootNode (constantInput P) (σ i) := by
    rw [map_mul,fieldRename_map,hg]
    congr 1
    change (fieldRename σ).toRingHom (HermiteJets.doublePoleResidue rootNode (constantInput P) i) = _
    rw [HermiteJets.doublePoleResidue_map,he,fieldRename_constantInput,
      HermiteJets.doublePoleResidue_reindex]
  simp_rw [hf]
  exact Equiv.sum_comp σ (fun i : V => rootFieldMap (g i) *
    HermiteJets.doublePoleResidue rootNode (constantInput P) i)


private theorem denominator_map_ne_zero (i : V) : rootFieldMap (denominator i) ≠ 0 := by
  intro h
  apply denominator_ne_zero i
  apply IsFractionRing.injective (RootRing V) (RootField V)
  rwa [map_zero]

/-- In the root variables the functional has a symmetric polynomial of
width at most a-2 for each constant test polynomial. -/
theorem weightedFunctional_constant_integral [Nontrivial V] {a : ℕ}
    (g : V → RootRing V) (hdeg : ∀ i k, (g i).degreeOf k ≤ a)
    (hpair : ∀ i j, (MvPolynomial.X i-MvPolynomial.X j)^3 ∣ g i-g j)
    (hequiv : ∀ (σ : Equiv.Perm V) i, MvPolynomial.rename σ (g i) = g (σ i))
    (P : ℂ[X]) (hP : P.natDegree < 2*Fintype.card V-1) :
    ∃ F : RootRing V, rootFieldMap F = weightedFunctional g (constantInput P) ∧
      F.IsSymmetric ∧ (F ≠ 0 → ∀ k, F.degreeOf k+2 ≤ a) := by
  let N : V → RootRing V := residueNumerator (P.map MvPolynomial.C)
  obtain ⟨F,hF⟩ := weightedFractions_integral g N hpair (weightedFunctional_unweighted_sum (V:=V) hP)
  have hF' : rootFieldMap F = weightedFunctional g (constantInput P) := by
    rw [weightedFunctional_constant_polynomial]
    exact hF
  refine ⟨F,hF',?_,?_⟩
  · intro σ
    apply IsFractionRing.injective (RootRing V) (RootField V)
    rw [← fieldRename_map,hF',weightedFunctional_constant_fixed g hequiv P σ]
  · intro hF₀ k
    choose Q hQ _ using exists_commonDenominator_quotient (V:=V)
    have hn (i : V) : rootFieldMap (N i*Q i) =
        rootFieldMap (commonDenominator : RootRing V) *
          (rootFieldMap (N i) / rootFieldMap (denominator i)) := by
      rw [hQ i,map_mul,map_mul]
      field_simp [denominator_map_ne_zero i]
    have hz : (∑ i, N i*Q i) = 0 := by
      apply IsFractionRing.injective (RootRing V) (RootField V)
      rw [map_sum,map_zero]
      simp_rw [hn]
      rw [← Finset.mul_sum]
      have he : (∑ i : V, rootFieldMap (N i) / rootFieldMap (denominator i)) = 0 :=
        weightedFunctional_unweighted_sum (V:=V) hP
      rw [he,mul_zero]
    have hw : commonDenominator * F = ∑ i, g i*(N i*Q i) := by
      apply IsFractionRing.injective (RootRing V) (RootField V)
      rw [map_mul,hF',weightedFunctional_constant_polynomial,mul_sum,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,hn]
      change _ = rootFieldMap (g i) *
        (rootFieldMap commonDenominator * (rootFieldMap (N i) / rootFieldMap (denominator i)))
      ring
    exact weightedNumerator_degree_bound g N Q F k hF₀ hQ hz hw (fun i => hdeg i k)
      (fun i hi => degreeOf_residueNumerator_constant hi P) (exists_ne k)

end
end Foulkes.MarkedBinary.RootResidues
