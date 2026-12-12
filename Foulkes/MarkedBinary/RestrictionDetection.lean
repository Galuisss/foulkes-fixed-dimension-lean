import Foulkes.MarkedBinary.UniversalRestriction

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

private def splitRestrictionMap (b q : ℕ) :
    RestrictionPolynomial q →ₐ[ℂ] MvPolynomial (FormLetter q) (FactorPolynomial b q) :=
  aeval (Sum.elim X (C ∘ formalCoefficients b q))

private theorem splitRestrictionMap_coeff {b q : ℕ} (P : RestrictionPolynomial q) (d : FormIndex q) :
    (splitRestrictionMap b q P).coeff d =
      aeval (formalCoefficients b q) ((sumAlgEquiv ℂ (FormLetter q) (FormIndex q) P).coeff d) := by
  let g : MvPolynomial (FormLetter q) (Equation q) →+*
      MvPolynomial (FormLetter q) (FactorPolynomial b q) :=
    MvPolynomial.map (aeval (formalCoefficients b q)).toRingHom
  have h : (splitRestrictionMap b q).toRingHom =
      g.comp (sumAlgEquiv ℂ (FormLetter q) (FormIndex q)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [splitRestrictionMap,g]
    · intro j
      cases j <;> simp [splitRestrictionMap,g]
  change ((splitRestrictionMap b q).toRingHom P).coeff d = _
  rw [h, RingHom.comp_apply]
  exact coeff_map _ _ _

private def spreadFactorImage {b q : ℕ} (i : Fin (b+1)) (j : FormLetter q) :
    MvPolynomial (FormLetter q) (FactorPolynomial b q) :=
  Fin.cases (X j) (fun i => C (X (factorOccurrence i j))) i

private def spreadFactors (b q : ℕ) :
    FactorPolynomial (b+1) q →ₐ[ℂ] MvPolynomial (FormLetter q) (FactorPolynomial b q) :=
  aeval (Sum.elim (fun p => spreadFactorImage p.1 (.inl p.2))
    (fun p => spreadFactorImage p.1 (.inr p.2)))

private theorem spreadFactors_apply_occurrence {b q : ℕ} (i : Fin (b+1)) (j : FormLetter q) :
    spreadFactors b q (X (factorOccurrence i j)) = spreadFactorImage i j := by
  cases j <;> simp [spreadFactors,factorOccurrence]

private theorem spreadFactors_formalCoefficients {b q : ℕ} (d : FormIndex q) :
    spreadFactors b q (formalCoefficients (b+1) q d) =
      ((∑ j : FormLetter q, C (X j) * X j) * MvPolynomial.map C (formalSplit :
        MvPolynomial (FormLetter q) (FactorPolynomial b q))).coeff d := by
  change (spreadFactors b q).toRingHom (formalSplit.coeff d) = _
  rw [← coeff_map]
  apply congrArg (fun P : MvPolynomial (FormLetter q) (MvPolynomial (FormLetter q) (FactorPolynomial b q)) => P.coeff d)
  simp only [formalSplit, map_prod, map_sum, map_mul, map_C, map_X,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, spreadFactors_apply_occurrence]
  rw [Fin.prod_univ_succ]
  simp only [spreadFactorImage, Fin.cases_zero, Fin.cases_succ]

private theorem splitRestriction_restriction_zero {b q : ℕ} (F : Equation q)
    (hz : aeval (formalCoefficients (b+1) q) F = 0) :
    splitRestrictionMap b q (restriction F) = 0 := by
  unfold splitRestrictionMap
  rw [show (C ∘ formalCoefficients b q : FormIndex q → _) =
    (fun d => (MvPolynomial.map C (formalSplit : MvPolynomial (FormLetter q) (FactorPolynomial b q))).coeff d)
    by funext d; rw [coeff_map]; rfl]
  rw [restriction_aeval]
  have he : (fun d => ((∑ j : FormLetter q, C (X j) * X j) *
      MvPolynomial.map C (formalSplit : MvPolynomial (FormLetter q) (FactorPolynomial b q))).coeff d) =
      spreadFactors b q ∘ formalCoefficients (b+1) q :=
    funext (fun d => (spreadFactors_formalCoefficients d).symm)
  rw [he]
  change ((aeval (spreadFactors b q ∘ formalCoefficients (b+1) q)) F) = _
  have hh : aeval (spreadFactors b q ∘ formalCoefficients (b+1) q) =
      (spreadFactors b q).comp (aeval (formalCoefficients (b+1) q)) := by
    ext d
    simp
  rw [hh, AlgHom.comp_apply,hz,map_zero]

private theorem restrictionDerivative_split_zero {b q : ℕ} (F : Equation q) (h : Fin q)
    (hz : aeval (formalCoefficients (b+1) q) F = 0) :
    splitRestrictionMap b q (restrictionDerivative F h) = 0 := by
  unfold splitRestrictionMap restrictionDerivative
  rw [aeval_sumElim_pderiv_inl]
  change pderiv (Sum.inr h) (splitRestrictionMap b q (restriction F)) = _
  rw [splitRestriction_restriction_zero F hz,map_zero]

/-- Detection on the remaining factors, with fewer markers, proves the
universal derivative of the one-factor restriction vanishes. -/
theorem restrictionDerivative_zero {a b q : ℕ} (F : Equation q) (h : Fin q)
    (hom : F.IsHomogeneous a) (degree : ∀ d ∈ F.vars, d.degree = b+1)
    (marked : ∀ j, F.IsWeightedHomogeneous (coefficientMarkerWeight j) 1)
    (split : aeval (formalCoefficients (b+1) q) F = 0)
    (lower : FewerMarkerDetection q a b) : restrictionDerivative F h = 0 := by
  have hz := restrictionDerivative_split_zero F h split
  apply (sumAlgEquiv ℂ (FormLetter q) (FormIndex q)).injective
  rw [map_zero]
  apply MvPolynomial.ext
  intro s
  change restrictionComponent F h s = 0
  let J : Finset (Fin q) := univ.filter (fun j => j ≠ h ∧ s (.inr j) = 0)
  have hJ : J ≠ univ := by
    intro he
    have hj : h ∈ J := he ▸ mem_univ h
    exact (mem_filter.mp hj).2.1 rfl
  apply lower J hJ (restrictionComponent F h s) (restrictionComponent_homogeneous F h s hom)
    (restrictionComponent_formDegree F h s degree)
  · intro j
    have hw := restrictionComponent_markerWeight F h s marked j
    by_cases hj : j=h <;> by_cases hs : s (.inr j) = 0 <;> simpa [J,hj,hs] using hw
  · have hw := congrArg (fun P : MvPolynomial (FormLetter q) (FactorPolynomial b q) => P.coeff s) hz
    simpa only [restrictionComponent, splitRestrictionMap_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using hw

/-- The actual formal factor derivative is the specialization of the universal
restriction derivative, provided the remaining form is held fixed. -/
theorem factorDerivativeVanishes_of_restriction {b q : ℕ} (F : Equation q)
    (hzero : ∀ h, restrictionDerivative F h = 0) : FactorDerivativeVanishes b q F := by
  intro i h B _ hB
  let L (j : FormLetter q) := Polynomial.C (X (factorOccurrence i j) : FactorPolynomial b q)
  let P : RestrictionVariable q → Polynomial (FactorPolynomial b q) := Sum.elim L (fun d => B.coeff d)
  let D : Derivation ℂ (Polynomial (FactorPolynomial b q)) (Polynomial (FactorPolynomial b q)) :=
    fixedParameterDerivation (pderiv (Sum.inr (i,h)) :
    Derivation ℂ (FactorPolynomial b q) (FactorPolynomial b q))
  have hX (j : RestrictionVariable q) : D (P j) =
      aeval P (pderiv (Sum.inl (Sum.inr h)) (X j : RestrictionPolynomial q)) := by
    classical
    cases j with
    | inl t =>
      cases t with
      | inl k =>
        simp [P,L,D,factorOccurrence,pderiv_X]
      | inr k =>
        by_cases hk : k=h
        · subst k
          simp [P,L,D,factorOccurrence,pderiv_X]
        · simp [P,L,D,factorOccurrence,pderiv_X,hk]
    | inr d =>
      simpa [P,pderiv_X] using hB d
  have he := derivation_aeval_intertwine (restriction F) P D (pderiv (Sum.inl (Sum.inr h))) hX
  change D (aeval P (restriction F)) = aeval P (restrictionDerivative F h) at he
  rw [hzero, map_zero] at he
  have hL : (∑ j, C (L j) * X j) = MvPolynomial.map Polynomial.C (formalLinear i) := by
    simp [L,formalLinear]
  rw [show P = Sum.elim L (fun d => B.coeff d) from rfl, restriction_aeval, hL] at he
  exact he

/-- The higher-marker reduction consumes only detection hypotheses with
fewer markers, at the three smaller parameter pairs used in the proof. -/
theorem higher_marker_equation_zero_of_smaller {a b q : ℕ}
    (ha : 2 ≤ a) (hq : 3 ≤ q) (hdepth : a+q ≤ b) (F : Equation q)
    (haF : F.IsHomogeneous a) (formDegree : ∀ d ∈ F.vars, d.degree = b)
    (marked : ∀ h, F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1)
    (split : aeval (formalCoefficients b q) F = 0)
    (shorter : FewerMarkerDetection q a (b-1))
    (same_degree : FewerMarkerDetection q a b)
    (lower_degree : FewerMarkerDetection q (a-1) b) : F = 0 := by
  apply higher_marker_equation_zero_of_fewer_markers ha hq hdepth F haF formDegree marked split
    _ same_degree lower_degree
  apply factorDerivativeVanishes_of_restriction F
  intro h
  have hb : b-1+1=b := by omega
  exact restrictionDerivative_zero F h haF (by rwa [hb]) marked (by rwa [hb]) shorter

end
end Foulkes.MarkedBinary
