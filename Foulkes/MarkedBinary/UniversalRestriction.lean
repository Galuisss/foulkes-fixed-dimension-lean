import Foulkes.MarkedBinary.Recursion
import Foulkes.FrameInterpolation.CoefficientTransport

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

abbrev RestrictionVariable (q : ℕ) := FormLetter q ⊕ FormIndex q
abbrev RestrictionPolynomial (q : ℕ) := MvPolynomial (RestrictionVariable q) ℂ

/-- The coefficient of a linear factor times a form, with separate variables
for the coefficients of the two arguments. -/
def restrictionCoordinate {q : ℕ} (d : FormIndex q) : RestrictionPolynomial q :=
  ∑ j : FormLetter q, if d j = 0 then 0 else X (.inl j) * X (.inr (d-Finsupp.single j 1))

def restriction {q : ℕ} (F : Equation q) : RestrictionPolynomial q :=
  aeval restrictionCoordinate F

def restrictionDerivative {q : ℕ} (F : Equation q) (h : Fin q) : RestrictionPolynomial q :=
  pderiv (.inl (.inr h)) (restriction F)

theorem restrictionCoordinate_aeval {q : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (L : FormLetter q → R) (B : MvPolynomial (FormLetter q) R) (d : FormIndex q) :
    aeval (Sum.elim L (fun s => B.coeff s)) (restrictionCoordinate d) =
      ((∑ j, C (L j) * X j)*B).coeff d := by
  simp only [restrictionCoordinate, map_sum, Finset.sum_mul, coeff_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, coeff_C_mul, coeff_X_mul']
  simp only [Finsupp.mem_support_iff]
  by_cases hj : d j = 0 <;> simp [hj]

theorem restriction_aeval {q : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (F : Equation q) (L : FormLetter q → R) (B : MvPolynomial (FormLetter q) R) :
    aeval (Sum.elim L (fun s => B.coeff s)) (restriction F) =
      aeval (fun d => ((∑ j, C (L j) * X j)*B).coeff d) F := by
  let f : RestrictionPolynomial q →ₐ[ℂ] R := aeval (Sum.elim L (fun s => B.coeff s))
  have h : f.comp (aeval restrictionCoordinate) =
      aeval (fun d => ((∑ j, C (L j) * X j)*B).coeff d) := by
    ext d
    simpa only [AlgHom.comp_apply, aeval_X] using restrictionCoordinate_aeval L B d
  exact DFunLike.congr_fun h F

private def restrictionMarkerWeight {q : ℕ} (h : Fin q) : RestrictionVariable q → ℕ :=
  Sum.elim (Pi.single (.inr h) 1) (coefficientMarkerWeight h)

private def restrictionFormWeight {q : ℕ} : RestrictionVariable q → ℕ :=
  Sum.elim (fun _ => 0) (fun _ => 1)

private theorem restrictionCoordinate_markerWeight {q : ℕ} (h : Fin q) (d : FormIndex q) :
    (restrictionCoordinate d).IsWeightedHomogeneous (restrictionMarkerWeight h) (coefficientMarkerWeight h d) := by
  unfold restrictionCoordinate
  apply IsWeightedHomogeneous.sum
  intro j _
  split_ifs with hj
  · exact isWeightedHomogeneous_zero _ _ _
  have he := (isWeightedHomogeneous_X ℂ (restrictionMarkerWeight h) (.inl j)).mul
    (isWeightedHomogeneous_X ℂ (restrictionMarkerWeight h) (.inr (d-Finsupp.single j 1)))
  have hsum : restrictionMarkerWeight h (.inl j) +
      restrictionMarkerWeight h (.inr (d-Finsupp.single j 1)) = coefficientMarkerWeight h d := by
    by_cases hh : j = Sum.inr h
    · subst j
      simp only [restrictionMarkerWeight, coefficientMarkerWeight, Sum.elim_inl,
        Sum.elim_inr, Pi.single_eq_same, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simp [restrictionMarkerWeight, coefficientMarkerWeight, hh, Ne.symm hh]
  rw [← hsum]
  exact he

private theorem restrictionCoordinate_formWeight {q : ℕ} (d : FormIndex q) :
    (restrictionCoordinate d).IsWeightedHomogeneous restrictionFormWeight 1 := by
  unfold restrictionCoordinate
  apply IsWeightedHomogeneous.sum
  intro j _
  split_ifs
  · exact isWeightedHomogeneous_zero _ _ _
  exact (isWeightedHomogeneous_X ℂ restrictionFormWeight (.inl j)).mul
    (isWeightedHomogeneous_X ℂ restrictionFormWeight (.inr (d-Finsupp.single j 1)))

theorem restrictionDerivative_markerWeight {q : ℕ} {F : Equation q} {h : Fin q}
    (marked : ∀ j, F.IsWeightedHomogeneous (coefficientMarkerWeight j) 1) (j : Fin q) :
    (restrictionDerivative F h).IsWeightedHomogeneous (restrictionMarkerWeight j)
      (if j=h then 0 else 1) := by
  have hom := weighted_aeval (marked j) restrictionCoordinate (restrictionCoordinate_markerWeight j)
  apply hom.pderiv
  by_cases hh : j=h
  · simp [restrictionMarkerWeight,hh]
  · simp [restrictionMarkerWeight,hh,Ne.symm hh]

theorem restrictionDerivative_formWeight {q a : ℕ} {F : Equation q} {h : Fin q}
    (hom : F.IsHomogeneous a) :
    (restrictionDerivative F h).IsWeightedHomogeneous restrictionFormWeight a := by
  have hh := weighted_aeval hom restrictionCoordinate restrictionCoordinate_formWeight
  exact hh.pderiv (by rfl)

private theorem restrictionCoordinate_formDegree {q b : ℕ} {d t : FormIndex q}
    (hdeg : d.degree = b) (ht : Sum.inr t ∈ (restrictionCoordinate d).vars) :
    t.degree = b-1 := by
  rw [restrictionCoordinate] at ht
  have hsome := vars_sum_subset univ _ ht
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hsome
  by_cases hd : d j = 0
  · simp [hd] at hj
  · have hw := vars_mul (X (Sum.inl j) : RestrictionPolynomial q)
      (X (Sum.inr (d-Finsupp.single j 1))) (by simpa [hd] using hj)
    have he : t = d-Finsupp.single j 1 := by simpa using hw
    have hdeg' := Finsupp.weight_sub_single_add (w := fun _ : FormLetter q => (1:ℕ)) hd
    simp only [← Finsupp.degree_eq_weight_one, hdeg] at hdeg'
    rw [he]
    omega

theorem restrictionDerivative_formDegree {q b : ℕ} (F : Equation q) (h : Fin q)
    (hdeg : ∀ d ∈ F.vars, d.degree = b) (t : FormIndex q)
    (ht : Sum.inr t ∈ (restrictionDerivative F h).vars) : t.degree = b-1 := by
  have hw := vars_pderiv_subset (restriction F) (Sum.inl (Sum.inr h)) ht
  obtain ⟨d,hd,hdt⟩ := mem_vars_bind₁ restrictionCoordinate F hw
  exact restrictionCoordinate_formDegree (hdeg d hd) hdt

/-- Fixing the powers of the distinguished factor leaves one equation on
the remaining form coefficients. -/
def restrictionComponent {q : ℕ} (F : Equation q) (h : Fin q) (s : FormIndex q) : Equation q :=
  (sumAlgEquiv ℂ (FormLetter q) (FormIndex q) (restrictionDerivative F h)).coeff s

private theorem weight_sumElim {σ τ : Type*} (w : σ → ℕ) (v : τ → ℕ) (d : σ →₀ ℕ) (e : τ →₀ ℕ) :
    (d.sumElim e).weight (Sum.elim w v) = d.weight w + e.weight v := by
  rw [Finsupp.sumElim_eq_add, map_add]
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index_inj Sum.inl_injective,
    Finsupp.sum_mapDomain_index_inj Sum.inr_injective]
  rfl

theorem restrictionComponent_homogeneous {q a : ℕ} (F : Equation q) (h : Fin q) (s : FormIndex q)
    (hom : F.IsHomogeneous a) : (restrictionComponent F h s).IsHomogeneous a := by
  intro d hd
  rw [restrictionComponent, Foulkes.FrameInterpolation.coeff_sumAlgEquiv] at hd
  have hw := restrictionDerivative_formWeight (h:=h) hom hd
  change (s.sumElim d).weight (Sum.elim (fun _ => 0) (fun _ => 1)) = a at hw
  rw [weight_sumElim] at hw
  simpa [Finsupp.weight_apply] using hw

theorem restrictionComponent_formDegree {q b : ℕ} (F : Equation q) (h : Fin q) (s : FormIndex q)
    (hdeg : ∀ d ∈ F.vars, d.degree = b) (t : FormIndex q) (ht : t ∈ (restrictionComponent F h s).vars) :
    t.degree = b-1 := by
  obtain ⟨d,hd,hdt⟩ := (mem_vars_iff_mem_support t).mp ht
  rw [mem_support_iff, restrictionComponent, Foulkes.FrameInterpolation.coeff_sumAlgEquiv] at hd
  apply restrictionDerivative_formDegree F h hdeg t
  exact (mem_vars_iff_mem_support (Sum.inr t)).mpr ⟨s.sumElim d,mem_support_iff.mpr hd,by simpa [Finsupp.mem_support_iff] using hdt⟩

/-- A nonzero component records exactly the unused markers after differentiation
and fixing the marked powers in the distinguished linear factor. -/
theorem restrictionComponent_markerWeight {q : ℕ} (F : Equation q) (h : Fin q) (s : FormIndex q)
    (marked : ∀ j, F.IsWeightedHomogeneous (coefficientMarkerWeight j) 1) (j : Fin q) :
    (restrictionComponent F h s).IsWeightedHomogeneous (coefficientMarkerWeight j)
      (if j=h ∨ s (.inr j) ≠ 0 then 0 else 1) := by
  intro d hd
  rw [restrictionComponent, Foulkes.FrameInterpolation.coeff_sumAlgEquiv] at hd
  have hw := restrictionDerivative_markerWeight (h:=h) marked j hd
  have he : (s.sumElim d).weight (restrictionMarkerWeight j) =
      s (.inr j) + d.weight (coefficientMarkerWeight j) := by
    rw [restrictionMarkerWeight,weight_sumElim,Finsupp.weight_single_one_apply]
  rw [he] at hw
  by_cases hj : j=h <;> by_cases hs : s (.inr j) = 0 <;> simp [hj,hs] at hw ⊢ <;> omega

end
end Foulkes.MarkedBinary
