import Foulkes.MarkedBinary.FactorRestriction

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

def formShear {q : ℕ} {R : Type*} [CommRing R] (h : Fin q) (k : Fin 2) :
    Derivation R (MvPolynomial (FormLetter q) R) (MvPolynomial (FormLetter q) R) :=
  (X (Sum.inr h) : MvPolynomial (FormLetter q) R) • pderiv (R:=R) (Sum.inl k)

def factorShear {b q : ℕ} (h : Fin q) (k : Fin 2) :
    Derivation ℂ (FactorPolynomial b q) (FactorPolynomial b q) :=
  ∑ i : Fin b, (X (Sum.inl (i,k)) : FactorPolynomial b q) • pderiv (Sum.inr (i,h))

theorem factorShear_apply {b q : ℕ} (h : Fin q) (k : Fin 2) (P : FactorPolynomial b q) :
    factorShear h k P = ∑ i, X (Sum.inl (i,k)) * pderiv (Sum.inr (i,h)) P := by
  simp only [factorShear, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

private theorem factorShear_factorOccurrence {b q : ℕ} (i : Fin b) (h : Fin q) (k : Fin 2)
    (v : FormLetter q) : factorShear h k (X (factorOccurrence i v)) =
      if v = .inr h then X (Sum.inl (i,k)) else 0 := by
  rw [factorShear_apply]
  cases v with
  | inl j =>
    have he (n : Fin b) : pderiv (Sum.inr (n,h)) (X (Sum.inl (i,j)) : FactorPolynomial b q) = 0 :=
      pderiv_X_of_ne (by simp)
    simp [factorOccurrence,he]
  | inr j =>
    by_cases hj : j=h
    · subst j
      simp [factorOccurrence,pderiv_X,Pi.single_apply]
    · have he (n : Fin b) :
        pderiv (Sum.inr (n,h)) (X (Sum.inr (i,j)) : FactorPolynomial b q) = 0 :=
        pderiv_X_of_ne (by simp [hj])
      simp [factorOccurrence,he,hj]

private theorem formShear_formalLinear {b q : ℕ} (i : Fin b) (h : Fin q) (k : Fin 2) :
    formShear h k (formalLinear i) =
      C (X (Sum.inl (i,k)) : FactorPolynomial b q) * X (Sum.inr h) := by
  unfold formalLinear
  rw [map_sum]
  have he (j : FormLetter q) :
      formShear h k (C (X (factorOccurrence i j)) * X j) =
        if j = .inl k then C (X (Sum.inl (i,k)) : FactorPolynomial b q) * X (Sum.inr h) else 0 := by
    by_cases h' : j = .inl k
    · subst j
      simp [formShear, factorOccurrence, Derivation.smul_apply, mul_comm]
    · simp [formShear, Derivation.smul_apply, pderiv_X_of_ne h', h']
  simp only [he, sum_ite_eq', mem_univ, ite_true]

private theorem factorShear_coeff_linear {b q : ℕ} (i : Fin b) (h : Fin q) (k : Fin 2)
    (d : FormIndex q) :
    factorShear h k ((formalLinear i).coeff d) = (formShear h k (formalLinear i)).coeff d := by
  rw [formShear_formalLinear]
  unfold formalLinear
  simp only [coeff_sum, coeff_C_mul, coeff_X, mul_ite, mul_one, mul_zero, map_sum]
  by_cases he : Finsupp.single (Sum.inr h : FormLetter q) 1 = d
  · rw [Finset.sum_eq_single_of_mem (Sum.inr h) (mem_univ _)]
    · simp [he, factorShear_factorOccurrence]
    · intro j _ hj
      by_cases hk' : Finsupp.single j 1 = d
      · simp [hk', factorShear_factorOccurrence, hj]
      · simp [hk']
  · apply Eq.trans (Finset.sum_eq_zero ?_) (by simp [he])
    intro j _
    by_cases hj : j = Sum.inr h
    · simp [hj,he]
    · by_cases hk' : Finsupp.single j 1 = d
      · simp [hk', factorShear_factorOccurrence, hj]
      · simp [hk']

/-- Shearing all formal factors differentiates the coefficients of their product
by the infinitesimal linear change of the form variables. -/
theorem factorShear_formalCoefficients {b q : ℕ} (h : Fin q) (k : Fin 2) (d : FormIndex q) :
    factorShear (b:=b) h k (formalCoefficients b q d) = (formShear h k formalSplit).coeff d := by
  change factorShear h k ((∏ i : Fin b, formalLinear i).coeff d) =
    (formShear h k (∏ i : Fin b, formalLinear i)).coeff d
  induction (univ : Finset (Fin b)) using Finset.induction_on generalizing d with
  | empty =>
    simp only [prod_empty, coeff_one, (formShear h k).map_one_eq_zero,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs <;> simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Derivation.leibniz]
    simp only [smul_eq_mul]
    rw [mul_comm (∏ j ∈ s, formalLinear j) (formShear h k (formalLinear i))]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul, map_sum,
      Derivation.leibniz, smul_eq_mul, factorShear_coeff_linear, ih, Finset.sum_add_distrib]
    apply congrArg₂ (fun (x y : FactorPolynomial b q) => x+y)
    · rfl
    · apply Finset.sum_congr rfl
      intro p _
      exact mul_comm _ _

private def shiftIndex {q : ℕ} (h : Fin q) (k : Fin 2) (d : FormIndex q) : FormIndex q :=
  d - Finsupp.single (.inr h) 1 + Finsupp.single (.inl k) 1

private def shiftMultiplicity {q : ℕ} (h : Fin q) (k : Fin 2) (d : FormIndex q) : ℕ :=
  if d (.inr h) = 0 then 0 else shiftIndex h k d (.inl k)

private theorem coeff_formShear {q : ℕ} {R : Type*} [CommRing R] (h : Fin q) (k : Fin 2)
    (P : MvPolynomial (FormLetter q) R) (d : FormIndex q) :
    (formShear h k P).coeff d = (shiftMultiplicity h k d : R) * P.coeff (shiftIndex h k d) := by
  simp only [formShear, Derivation.smul_apply, smul_eq_mul, coeff_X_mul', shiftMultiplicity, shiftIndex,
    Finsupp.mem_support_iff]
  by_cases hh : d (Sum.inr h) = 0
  · simp [hh]
  · simp [hh, coeff_pderiv, mul_comm]

/-- The infinitesimal shear on equations in the original coefficient variables. -/
def equationShear {q : ℕ} (h : Fin q) (k : Fin 2) : Derivation ℂ (Equation q) (Equation q) :=
  mkDerivation ℂ fun d => (shiftMultiplicity h k d : ℂ) • X (shiftIndex h k d)

theorem equationShear_X {q : ℕ} (h : Fin q) (k : Fin 2) (d : FormIndex q) :
    equationShear h k (X d) = (shiftMultiplicity h k d : ℂ) • X (shiftIndex h k d) :=
  mkDerivation_X _ _ d

/-- The form shear of the direction inserts the missing marker and differentiates
the binary direction in the chosen binary coordinate. -/
theorem formShear_markedDirection {q : ℕ} (h : Fin q) (k : Fin 2) (J : Finset (Fin q))
    (hn : h ∉ J) (S : Binary) :
    formShear h k (markedDirection J S) = markedDirection (insert h J) (pderiv k S) := by
  have hp (A : Finset (Fin q)) : pderiv (Sum.inl k : FormLetter q)
      (∏ j ∈ A, X (Sum.inr j) : MvPolynomial (FormLetter q) ℂ) = 0 := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert j s hs ih => simp [prod_insert hs, ih]
  simp only [formShear, Derivation.smul_apply, smul_eq_mul, markedDirection,
    LinearMap.coe_mk, AddHom.coe_mk, pderiv_mul, hp, zero_mul, zero_add,
    pderiv_rename Sum.inl_injective, prod_insert hn, mul_assoc]

/-- Infinitesimal shear invariance of a coefficient equation gives the mixed
gradient identity used at the full set of markers. -/
theorem shear_of_equation_invariance {b q : ℕ} (F : Equation q) (h : Fin q) (k : Fin 2)
    (inv : equationShear h k F = 0) (S : Binary) :
    (∑ i : Fin b, X (Sum.inl (i,k)) *
        markedDerivative i h (coefficientGradient F (univ.erase h)) S) +
      coefficientGradient F univ (pderiv k S) = 0 := by
  let J : Finset (Fin q) := univ.erase h
  let T := markedDirection J S
  let W := markedDirection (univ : Finset (Fin q)) (pderiv k S)
  let P := formalCoefficients b q
  let U (d : FormIndex q) : FactorPolynomial b q := C (T.coeff d)
  let V (d : FormIndex q) : FactorPolynomial b q := C (W.coeff d)
  have hU (d : FormIndex q) : factorShear (b:=b) h k (U d) = 0 := derivation_C _ _
  have hP (d : FormIndex q) : factorShear h k (P d) =
      (shiftMultiplicity h k d : FactorPolynomial b q) * P (shiftIndex h k d) := by
    dsimp only [P]
    rw [factorShear_formalCoefficients, coeff_formShear]
    rfl
  have hV (d : FormIndex q) : V d =
      (shiftMultiplicity h k d : FactorPolynomial b q) * U (shiftIndex h k d) := by
    have hW : W = formShear h k T := by
      dsimp only [W,T]
      rw [formShear_markedDirection h k J (by simp [J]), show insert h J = univ by simp [J]]
    simp only [V,U,hW,coeff_formShear,map_mul,map_natCast]
  have hX (d : FormIndex q) : aeval (fun j => Polynomial.C (P j) + Polynomial.X * Polynomial.C (U j))
      (equationShear h k (X d)) =
      Polynomial.C (factorShear h k (P d)) + Polynomial.X * Polynomial.C (V d) := by
    rw [equationShear_X, Nat.cast_smul_eq_nsmul, map_nsmul, aeval_X, hP,hV]
    simp only [nsmul_eq_mul, map_mul, map_natCast, mul_add]
    ring
  have he := gradient_of_infinitesimal_covariance F P U V (factorShear h k) (equationShear h k)
    inv hU hX
  have hgrad₁ : (∑ j ∈ F.vars, U j * aeval P (pderiv j F)) = coefficientGradient F J S := by
    rw [coefficientGradient_apply]
  have hgrad₂ : (∑ j ∈ F.vars, V j * aeval P (pderiv j F)) = coefficientGradient F univ (pderiv k S) := by
    rw [coefficientGradient_apply]
  rw [hgrad₁,hgrad₂,factorShear_apply] at he
  exact he

/-- The actual split evaluation respects the infinitesimal coefficient shear.
In particular an equation vanishing on split points gives a sheared equation
vanishing on the same split points. -/
theorem equationShear_split_zero {b q : ℕ} (F : Equation q) (h : Fin q) (k : Fin 2)
    (hz : aeval (formalCoefficients b q) F = 0) :
    aeval (formalCoefficients b q) (equationShear h k F) = 0 := by
  have hX (d : FormIndex q) : factorShear (b:=b) h k (formalCoefficients b q d) =
      aeval (formalCoefficients b q) (equationShear h k (X d)) := by
    rw [factorShear_formalCoefficients, coeff_formShear, equationShear_X, Nat.cast_smul_eq_nsmul,
      map_nsmul, aeval_X, nsmul_eq_mul]
    rfl
  rw [← derivation_aeval_intertwine F (formalCoefficients b q) (factorShear h k) (equationShear h k) hX,
    hz, map_zero]

theorem equationShear_terms {q : ℕ} (F : Equation q) (h : Fin q) (k : Fin 2) :
    equationShear h k F = ∑ d ∈ F.vars, equationShear h k (X d) * pderiv d F := by
  simpa using derivation_aeval F X (equationShear h k)

theorem equationShear_total_homogeneous {q a : ℕ} (F : Equation q)
    (ha : 0 < a) (hom : F.IsHomogeneous a) (h : Fin q) (k : Fin 2) :
    (equationShear h k F).IsHomogeneous a := by
  rw [equationShear_terms]
  apply IsHomogeneous.sum
  intro d _
  have he : (equationShear h k (X d)).IsHomogeneous 1 := by
    rw [equationShear_X, ← C_mul']
    exact isHomogeneous_C_mul_X _ _
  have hh := he.mul (hom.pderiv (i:=d))
  rwa [show 1+(a-1)=a by omega] at hh

theorem equationShear_marker_homogeneous {q : ℕ} (F : Equation q)
    (hom : ∀ h, F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1)
    (h : Fin q) (k : Fin 2) (j : Fin q) :
    (equationShear h k F).IsWeightedHomogeneous (coefficientMarkerWeight j)
      (if j=h then 0 else 1) := by
  rw [equationShear_terms]
  apply IsWeightedHomogeneous.sum
  intro d hd
  by_cases hz : d (.inr h) = 0
  · rw [equationShear_X, show shiftMultiplicity h k d = 0 by simp [shiftMultiplicity,hz],
      Nat.cast_zero, zero_smul, zero_mul]
    exact isWeightedHomogeneous_zero _ _ _
  · have hj := exponent_squarefree_at F (hom j) d hd
    have hwide : coefficientMarkerWeight j (shiftIndex h k d) + (1 - coefficientMarkerWeight j d) =
        if j=h then 0 else 1 := by
      by_cases hh : j=h
      · subst j
        have hd1 : d (Sum.inr h) = 1 := by omega
        simp [coefficientMarkerWeight,shiftIndex,hd1]
      · have hh' := Ne.symm hh
        simp only [coefficientMarkerWeight, shiftIndex, Finsupp.add_apply, Finsupp.tsub_apply,
          Finsupp.single_apply, Sum.inr.injEq, Sum.inl_ne_inr, hh', ite_false, Nat.sub_zero,
          Nat.add_zero, hh]
        omega
    have hx : (equationShear h k (X d)).IsWeightedHomogeneous (coefficientMarkerWeight j)
        (coefficientMarkerWeight j (shiftIndex h k d)) := by
      rw [equationShear_X, ← C_mul']
      exact (isWeightedHomogeneous_X ℂ _ _).C_mul _
    have hp := (hom j).pderiv (i:=d) (n':=1 - coefficientMarkerWeight j d)
      (by exact Nat.sub_add_cancel hj)
    rw [← hwide]
    exact hx.mul hp

theorem vars_pderiv_subset {σ : Type*} (F : MvPolynomial σ ℂ) (i : σ) :
    (pderiv i F).vars ⊆ F.vars := by
  intro j hj
  obtain ⟨d,hd,hjd⟩ := (mem_vars_iff_mem_support j).mp hj
  have hc := mem_support_iff.mp hd
  rw [coeff_pderiv] at hc
  apply (mem_vars_iff_mem_support j).mpr
  refine ⟨d+Finsupp.single i 1, mem_support_iff.mpr (fun h => hc (by rw [h,zero_mul])), ?_⟩
  have hp : 0 < d j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hjd)
  exact Finsupp.mem_support_iff.mpr (Nat.ne_of_gt
    (hp.trans_le (Nat.le_add_right (d j) (Finsupp.single i 1 j))))

private theorem shiftIndex_degree {q : ℕ} (h : Fin q) (k : Fin 2) (d : FormIndex q)
    (hn : d (.inr h) ≠ 0) : (shiftIndex h k d).degree = d.degree := by
  simp only [shiftIndex, Finsupp.degree_eq_weight_one, map_add, Finsupp.weight_single, one_smul]
  exact Finsupp.weight_sub_single_add hn

/-- The supported variables of the sheared equation still represent coefficients
of forms of the original degree. -/
theorem equationShear_form_degree {q b : ℕ} (F : Equation q)
    (hom : ∀ d ∈ F.vars, d.degree = b) (h : Fin q) (k : Fin 2) :
    ∀ d ∈ (equationShear h k F).vars, d.degree = b := by
  rw [equationShear_terms]
  intro d hd
  have hsome := vars_sum_subset F.vars _ hd
  obtain ⟨j,hj,hdj⟩ := Finset.mem_biUnion.mp hsome
  have hvar := vars_mul (equationShear h k (X j)) (pderiv j F) hdj
  rcases Finset.mem_union.mp hvar with hw | hp
  · by_cases hz : j (.inr h) = 0
    · simp [equationShear_X, shiftMultiplicity, hz] at hw
    · rw [equationShear_X, ← C_mul'] at hw
      have hh := vars_mul (C (shiftMultiplicity h k j : ℂ)) (X (shiftIndex h k j)) hw
      simp only [vars_C, vars_X, empty_union, mem_singleton] at hh
      rw [hh, shiftIndex_degree h k j hz, hom j hj]
  · exact hom d (vars_pderiv_subset F j hp)

end
end Foulkes.MarkedBinary
