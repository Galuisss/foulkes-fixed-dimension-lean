import Foulkes.MarkedBinary.Gradient

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

abbrev FormLetter (q : ℕ) := Fin 2 ⊕ Fin q
abbrev FormIndex (q : ℕ) := FormLetter q →₀ ℕ
abbrev Equation (q : ℕ) := MvPolynomial (FormIndex q) ℂ

def factorOccurrence {b q : ℕ} (i : Fin b) : FormLetter q → FactorVariable b q
  | .inl k => .inl (i,k)
  | .inr j => .inr (i,j)

def factorWeight {b q : ℕ} (i : Fin b) : FactorVariable b q → ℕ :=
  Sum.elim (fun p => if p.1=i then 1 else 0) (fun p => if p.1=i then 1 else 0)

def coefficientMarkerWeight {q : ℕ} (h : Fin q) (d : FormIndex q) : ℕ := d (.inr h)

/-- The universal product of the (b) formal marked linear factors. -/
def formalSplit {b q : ℕ} : MvPolynomial (FormLetter q) (FactorPolynomial b q) :=
  ∏ i : Fin b, ∑ j : FormLetter q, C (X (factorOccurrence i j)) * X j

def formalCoefficients (b q : ℕ) (d : FormIndex q) : FactorPolynomial b q :=
  formalSplit.coeff d

def wordExponent {b q : ℕ} (w : Fin b → FormLetter q) : FormIndex q :=
  ∑ i, Finsupp.single (w i) 1

theorem formalCoefficients_eq_sum {b q : ℕ} (d : FormIndex q) :
    formalCoefficients b q d =
      ∑ w : Fin b → FormLetter q, if wordExponent w = d then
        ∏ i, X (factorOccurrence i (w i)) else 0 := by
  unfold formalCoefficients formalSplit
  rw [Fintype.prod_sum]
  simp only [coeff_sum]
  apply Finset.sum_congr rfl
  intro w _
  simp only [X, C_mul_monomial, mul_one, ← monomial_sum_prod, coeff_monomial, wordExponent]

theorem weighted_aeval {σ τ : Type*} {w : σ → ℕ} {v : τ → ℕ}
    {n : ℕ} {F : MvPolynomial σ ℂ} (hF : F.IsWeightedHomogeneous w n)
    (P : σ → MvPolynomial τ ℂ) (hP : ∀ i, (P i).IsWeightedHomogeneous v (w i)) :
    (aeval P F).IsWeightedHomogeneous v n := by
  rw [← F.support_sum_monomial_coeff, map_sum]
  apply IsWeightedHomogeneous.sum
  intro d hd
  rw [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod]
  apply IsWeightedHomogeneous.C_mul
  rw [← hF (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.sum]
  simp only [map_pow, aeval_X]
  exact IsWeightedHomogeneous.prod _ _ _ (fun i _ => (hP i).pow (d i))

private theorem formalCoefficients_homogeneous {b q : ℕ}
    (d : FormIndex q) (v : FactorVariable b q → ℕ) (n : ℕ)
    (h : ∀ w : Fin b → FormLetter q, wordExponent w = d →
      (∑ i, v (factorOccurrence i (w i))) = n) :
    (formalCoefficients b q d).IsWeightedHomogeneous v n := by
  rw [formalCoefficients_eq_sum]
  apply IsWeightedHomogeneous.sum
  intro w _
  split_ifs with hw
  · rw [← h w hw]
    exact IsWeightedHomogeneous.prod _ _ _ (fun i _ => isWeightedHomogeneous_X _ _ _)
  · exact isWeightedHomogeneous_zero _ _ _

theorem formalCoefficients_factorWeight {b q : ℕ} (d : FormIndex q) (i : Fin b) :
    (formalCoefficients b q d).IsWeightedHomogeneous (factorWeight i) 1 := by
  apply formalCoefficients_homogeneous
  intro w _
  have he (j : Fin b) : factorWeight i (factorOccurrence j (w j)) = if j=i then 1 else 0 := by
    cases w j <;> rfl
  simp only [he, sum_ite_eq', mem_univ, ite_true]

theorem formalCoefficients_markerWeight {b q : ℕ} (d : FormIndex q) (h : Fin q) :
    (formalCoefficients b q d).IsWeightedHomogeneous (markerWeight h) (coefficientMarkerWeight h d) := by
  apply formalCoefficients_homogeneous
  intro w hw
  rw [coefficientMarkerWeight, ← hw, wordExponent, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rcases w i with j | j
  · simp [factorOccurrence, markerWeight]
  · simp [factorOccurrence, markerWeight, Finsupp.single_apply]

/-- Insertion of a binary direction with the specified squarefree markers. -/
def markedDirection {q : ℕ} (J : Finset (Fin q)) :
    Binary →ₗ[ℂ] MvPolynomial (FormLetter q) ℂ where
  toFun S := (∏ j ∈ J, X (Sum.inr j)) * rename Sum.inl S
  map_add' S T := by simp [mul_add]
  map_smul' r S := by simp

theorem markedDirection_marker_homogeneous {q : ℕ} (J : Finset (Fin q)) (h : Fin q)
    (S : Binary) : (markedDirection J S).IsWeightedHomogeneous (Pi.single (.inr h) 1)
      (if h ∈ J then 1 else 0) := by
  have hn : (rename Sum.inl S : MvPolynomial (FormLetter q) ℂ).IsWeightedHomogeneous
      (Pi.single (.inr h) 1) 0 := by
    have hz : S.IsWeightedHomogeneous (fun _ => 0) 0 := by
      intro d _
      simp [Finsupp.weight_eq_sum]
    have he := weighted_aeval hz (fun j => X (Sum.inl j)) (fun j => by
      simpa using (isWeightedHomogeneous_X (R:=ℂ) (Pi.single (Sum.inr h : FormLetter q) 1) (Sum.inl j)))
    rw [rename_eq_aeval]
    exact he
  let v : FormLetter q → ℕ := Pi.single (.inr h) 1
  have hp : (∏ j ∈ J, X (.inr j) : MvPolynomial (FormLetter q) ℂ).IsWeightedHomogeneous v
      (∑ j ∈ J, v (.inr j)) :=
    IsWeightedHomogeneous.prod _ _ _ (fun j _ => isWeightedHomogeneous_X ℂ v (.inr j))
  have hi : (∑ j ∈ J, v (.inr j)) = if h ∈ J then 1 else 0 := by
    simp [v, Pi.single_apply]
  change IsWeightedHomogeneous _ ((_ : MvPolynomial (FormLetter q) ℂ) * _) _
  simpa only [hi, add_zero] using hp.mul hn

/-- Restrict the actual coefficient gradient to a squarefree marked direction
and to points given by universal split products. -/
def coefficientGradient {b q : ℕ} (F : Equation q) (J : Finset (Fin q)) :
    Binary →ₗ[ℂ] FactorPolynomial b q :=
  ∑ d ∈ F.vars, ((LinearMap.toSpanSingleton ℂ _ (aeval (formalCoefficients b q) (pderiv d F))).comp
    ((lcoeff ℂ d).comp (markedDirection J)))

theorem coefficientGradient_apply {b q : ℕ} (F : Equation q) (J : Finset (Fin q)) (S : Binary) :
    coefficientGradient (b:=b) F J S =
      ∑ d ∈ F.vars, C ((markedDirection J S).coeff d) * aeval (formalCoefficients b q) (pderiv d F) := by
  simp [coefficientGradient, LinearMap.sum_apply, C_mul']

/-- A squarefree marked direction removes precisely its own markers from the
weight of the coefficient equation. -/
theorem coefficientGradient_marker_weight {b q : ℕ} (F : Equation q) (J : Finset (Fin q))
    (h : Fin q) (hF : F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1)
    (S : Binary) :
    (coefficientGradient (b:=b) F J S).IsWeightedHomogeneous (markerWeight h)
      (if h ∈ J then 0 else 1) := by
  rw [coefficientGradient_apply]
  apply IsWeightedHomogeneous.sum
  intro d _
  by_cases hd : (markedDirection J S).coeff d = 0
  · simp [hd, isWeightedHomogeneous_zero]
  have hz : coefficientMarkerWeight h d = if h ∈ J then 1 else 0 := by
    have he := markedDirection_marker_homogeneous J h S hd
    simpa [Finsupp.weight_single_one_apply, coefficientMarkerWeight] using he
  have he : (if h ∈ J then 0 else 1) + coefficientMarkerWeight h d = 1 := by
    rw [hz]
    split_ifs <;> decide
  apply IsWeightedHomogeneous.C_mul
  exact weighted_aeval (hF.pderiv he)
    (formalCoefficients b q) (fun j => formalCoefficients_markerWeight j h)

/-- A gradient retains the weight of any marker absent from its direction. -/
theorem coefficientGradient_marker_homogeneous {b q : ℕ} (F : Equation q) (J : Finset (Fin q))
    (h : Fin q) (hn : h ∉ J) (hF : F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1)
    (S : Binary) :
    (coefficientGradient (b:=b) F J S).IsWeightedHomogeneous (markerWeight h) 1 := by
  simpa [hn] using coefficientGradient_marker_weight (b:=b) F J h hF S

private theorem coefficientGradient_factor_homogeneous {a b q : ℕ} (F : Equation q)
    (hF : F.IsHomogeneous a) (J : Finset (Fin q)) (S : Binary) (i : Fin b) :
    (coefficientGradient F J S).IsWeightedHomogeneous (factorWeight i) (a-1) := by
  rw [coefficientGradient_apply]
  apply IsWeightedHomogeneous.sum
  intro d _
  apply IsWeightedHomogeneous.C_mul
  exact weighted_aeval (hF.pderiv (i:=d)) (formalCoefficients b q)
    (fun j => formalCoefficients_factorWeight j i)

/-- Differentiating in a factor lowers its own total coordinate degree by one.
This gives the degree bound used in the proper-marker descent. -/
theorem coefficientGradient_low_degree {a b q : ℕ} (ha : 2 ≤ a) (F : Equation q)
    (hF : F.IsHomogeneous a) (J : Finset (Fin q)) (S : Binary) (i : Fin b) (h : Fin q) :
    (markedDerivative i h (coefficientGradient F J) S).degreeOf (Sum.inl (i,1)) ≤ a-2 := by
  have hw := coefficientGradient_factor_homogeneous F hF J S i
  have hp := hw.pderiv (i:=Sum.inr (i,h)) (n':=a-2) (by simp [factorWeight]; omega)
  apply degreeOf_le_iff.mpr
  intro d hd
  have he := hp (mem_support_iff.mp hd)
  rw [Finsupp.weight_eq_sum] at he
  have hh := Finset.single_le_sum (f:=fun k => d k • factorWeight i k)
    (fun k (_ : k ∈ (univ : Finset (FactorVariable b q))) => Nat.zero_le _) (mem_univ (Sum.inl (i,(1:Fin 2))))
  rw [he] at hh
  simpa [factorWeight] using hh

end
end Foulkes.MarkedBinary
