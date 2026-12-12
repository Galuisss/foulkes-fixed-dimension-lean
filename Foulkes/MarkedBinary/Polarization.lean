import Foulkes.MarkedBinary.Calculus
import Foulkes.MarkedBinary.GradientReduction

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

def universalGradient {b q : ℕ} (F : Equation q)
    (U : MvPolynomial (FormLetter q) (FactorPolynomial b q)) : FactorPolynomial b q :=
  ∑ d ∈ F.vars, U.coeff d * aeval (formalCoefficients b q) (pderiv d F)

def pointGradient {b q : ℕ} (F : Equation q)
    (U : MvPolynomial (FormLetter q) ℂ) : FactorPolynomial b q :=
  universalGradient F (MvPolynomial.map C U)

theorem pointGradient_markedDirection {b q : ℕ} (F : Equation q) (J : Finset (Fin q)) (S : Binary) :
    pointGradient (b:=b) F (markedDirection J S) = coefficientGradient F J S := by
  rw [coefficientGradient_apply]
  simp only [pointGradient, universalGradient, coeff_map]

def formalLinear {b q : ℕ} (i : Fin b) : MvPolynomial (FormLetter q) (FactorPolynomial b q) :=
  ∑ j : FormLetter q, C (X (factorOccurrence i j)) * X j

theorem universalGradient_factor_mul {b q : ℕ} (F : Equation q) (i : Fin b)
    (U : MvPolynomial (FormLetter q) ℂ) :
    universalGradient F (formalLinear i * MvPolynomial.map C U) =
      ∑ j : FormLetter q, X (factorOccurrence i j) * pointGradient F (X j * U) := by
  unfold formalLinear pointGradient universalGradient
  simp only [Finset.sum_mul, coeff_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [mul_assoc, coeff_C_mul, ← mul_assoc, map_mul, map_X]

private theorem markedDirection_inl_mul {q : ℕ} (J : Finset (Fin q)) (k : Fin 2) (S : Binary) :
    X (Sum.inl k) * markedDirection J S = markedDirection J (X k * S) := by
  change X (Sum.inl k) * ((∏ j ∈ J, X (Sum.inr j)) * rename Sum.inl S) =
    (∏ j ∈ J, X (Sum.inr j)) * rename Sum.inl (X k * S)
  rw [map_mul, rename_X, mul_left_comm]

private theorem markedDirection_inr_mul {q : ℕ} (J : Finset (Fin q)) (h : Fin q)
    (hn : h ∉ J) (S : Binary) :
    X (Sum.inr h) * markedDirection J S = markedDirection (insert h J) S := by
  change X (Sum.inr h) * ((∏ j ∈ J, X (Sum.inr j)) * rename Sum.inl S) =
    (∏ j ∈ insert h J, X (Sum.inr j)) * rename Sum.inl S
  rw [prod_insert hn, mul_assoc]

theorem pointGradient_duplicate_marker_zero {b q : ℕ} (F : Equation q) {h : Fin q}
    (hom : F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1)
    (J : Finset (Fin q)) (hh : h ∈ J) (S : Binary) :
    pointGradient (b:=b) F (X (.inr h) * markedDirection J S) = 0 := by
  unfold pointGradient universalGradient
  apply Finset.sum_eq_zero
  intro d hd
  have weight : (X (.inr h) * markedDirection J S : MvPolynomial (FormLetter q) ℂ).IsWeightedHomogeneous
      (Pi.single (.inr h) 1) 2 := by
    have hx : (X (.inr h) : MvPolynomial (FormLetter q) ℂ).IsWeightedHomogeneous
        (Pi.single (.inr h) 1) 1 := by
      simpa using isWeightedHomogeneous_X ℂ (Pi.single (Sum.inr h : FormLetter q) (1 : ℕ)) (Sum.inr h)
    have hj := markedDirection_marker_homogeneous J h S
    rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hh))] at hj
    exact hx.mul hj
  have hd0 : (X (Sum.inr h : FormLetter q) * markedDirection J S).coeff d = 0 := by
    by_contra! hn
    have he := weight hn
    rw [Finsupp.weight_single_one_apply] at he
    have hh := exponent_squarefree_at F hom d hd
    omega
  rw [coeff_map,hd0,map_zero,zero_mul]

/-- Expansion of multiplication by a factor in the direction argument.
Terms which would repeat a marker vanish on the supported coefficient variables. -/
theorem universalGradient_factor_marked {b q : ℕ} (F : Equation q)
    (hom : ∀ h, F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1)
    (i : Fin b) (J : Finset (Fin q)) (S : Binary) :
    universalGradient F (formalLinear i * MvPolynomial.map C (markedDirection J S)) =
      directionEvaluation i (coefficientGradient F J) S +
      ∑ h ∈ univ.filter (fun h => h ∉ J), X (Sum.inr (i,h)) * coefficientGradient F (insert h J) S := by
  rw [universalGradient_factor_mul, Fintype.sum_sum_type]
  apply congrArg₂ (· + ·)
  · simp only [factorOccurrence, markedDirection_inl_mul, pointGradient_markedDirection,
      directionEvaluation]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hj : h ∈ J
    · simp [hj, pointGradient_duplicate_marker_zero F (hom h) J hj S]
    · simp [hj, factorOccurrence, markedDirection_inr_mul J h hj, pointGradient_markedDirection]

private theorem pderiv_zero_of_weight_zero {σ : Type*} (v : σ → ℕ) (j : σ) (hj : 0 < v j)
    {F : MvPolynomial σ ℂ} (hom : F.IsWeightedHomogeneous v 0) : pderiv j F = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hm
  obtain ⟨d,hd,hdj⟩ := (mem_vars_iff_mem_support j).mp hm
  have hzero := hom (mem_support_iff.mp hd)
  rw [Finsupp.weight_apply,Finsupp.sum] at hzero
  have hle := Finset.single_le_sum (f:=fun k => d k • v k)
    (fun k (_ : k ∈ d.support) => Nat.zero_le _) hdj
  rw [hzero, nsmul_eq_mul, Nat.le_zero, mul_eq_zero] at hle
  rcases hle with hz | hz
  · exact (Finsupp.mem_support_iff.mp hdj) hz
  · exact (Nat.ne_of_gt hj) hz

/-- For a present marker, differentiation of its own gradient direction
in a factor coordinate is zero. -/
theorem markedDerivative_present_marker_zero {b q : ℕ} (F : Equation q) (J : Finset (Fin q))
    (h : Fin q) (hh : h ∈ J) (hom : F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1)
    (i : Fin b) (S : Binary) : markedDerivative i h (coefficientGradient F J) S = 0 := by
  have hw := coefficientGradient_marker_weight (b:=b) F J h hom S
  apply pderiv_zero_of_weight_zero (markerWeight h) (Sum.inr (i,h)) (by simp [markerWeight])
  simpa [hh] using hw

/-- The differentiated one-factor equation gives the mixed polarization
equation whenever the other added-marker gradients vanish. -/
theorem polar_of_factor_direction {b q : ℕ} (F : Equation q)
    (hom : ∀ h, F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1)
    (J : Finset (Fin q)) (h : Fin q) (hh : h ∉ J) (i : Fin b) (S : Binary)
    (larger : ∀ k, k ∉ J → k ≠ h → coefficientGradient (b:=b) F (insert k J) S = 0)
    (factor : pderiv (Sum.inr (i,h))
      (universalGradient F (formalLinear i * MvPolynomial.map C (markedDirection J S))) = 0) :
    directionEvaluation i (markedDerivative i h (coefficientGradient F J)) S +
      coefficientGradient F (insert h J) S = 0 := by
  have hpol := factor
  rw [universalGradient_factor_marked F hom] at hpol
  rw [Finset.sum_eq_single_of_mem h (by simp [hh])] at hpol
  · have hb : ∀ k : Fin 2,
        pderiv (Sum.inr (i,h)) (X (Sum.inl (i,k)) : FactorPolynomial b q) = 0 :=
      fun _ => pderiv_X_of_ne (by simp)
    simp only [map_add, directionEvaluation, map_sum, pderiv_mul, hb, zero_mul, zero_add,
      pderiv_X_self, one_mul] at hpol
    have he : pderiv (Sum.inr (i,h)) (coefficientGradient F (insert h J) S) = 0 :=
      markedDerivative_present_marker_zero F (insert h J) h (mem_insert_self _ _) (hom h) i S
    simpa only [he, mul_zero, add_zero, directionEvaluation, markedDerivative,
      LinearMap.comp_apply, Derivation.coeFn_coe] using hpol
  · intro k hk hne
    rw [larger k (mem_filter.mp hk).2 hne, mul_zero]

end
end Foulkes.MarkedBinary
