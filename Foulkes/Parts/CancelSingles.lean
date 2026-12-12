import Foulkes.Parts.PartIndex

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

noncomputable section

variable {t a n : ℕ}

private theorem degree_one_eq_single (m : Fin t →₀ ℕ) (hm : m.degree = 1) :
    ∃ i, m = Finsupp.single i 1 := by
  have hc : m.toMultiset.card = 1 := (Finsupp.card_toMultiset m).trans hm
  obtain ⟨i,hi⟩ := Multiset.card_eq_one.mp hc
  exact ⟨i,(Finsupp.toMultiset_eq_iff.mp hi).trans (Multiset.toFinsupp_singleton i)⟩

/-- Separate the singletons from the parts of degree at least two. -/
def separateSingletons (ha : 1 ≤ a) : Fin t ⊕ PartIndex t 2 a ≃ PartIndex t 1 a :=
  Equiv.ofBijective (Sum.elim
    (fun i => ⟨Finsupp.single i 1, by rw [Finsupp.degree_single]; exact ⟨le_rfl,ha⟩⟩)
    (fun m => ⟨m.val, m.property.1.trans' (by decide), m.property.2⟩)) (by
      constructor
      · intro p q h
        have he := congrArg (fun m : PartIndex t 1 a => m.val) h
        rcases p with p | p <;> rcases q with q | q
        · have hp : Finsupp.single p 1 = Finsupp.single q 1 := he
          by_contra hn
          have hpq : p ≠ q := fun hh => hn (congrArg Sum.inl hh)
          have hz := congrArg (fun m : Fin t →₀ ℕ => m p) hp
          simp [hpq] at hz
        · have hd := congrArg Finsupp.degree he
          change (Finsupp.single p 1).degree = q.val.degree at hd
          rw [Finsupp.degree_single] at hd
          omega
        · have hd := congrArg Finsupp.degree he
          change p.val.degree = (Finsupp.single q 1).degree at hd
          rw [Finsupp.degree_single] at hd
          omega
        · exact congrArg Sum.inr (Subtype.ext he)
      · intro m
        by_cases h : m.val.degree = 1
        · obtain ⟨i,hi⟩ := degree_one_eq_single m.val h
          exact ⟨.inl i, Subtype.ext hi.symm⟩
        · exact ⟨.inr ⟨m.val, by have := m.property; omega, m.property.2⟩, rfl⟩)

/-- The finite geometric product for all nonsingleton monomials. -/
def ordinaryPartProduct (t N B : ℕ) : P t :=
  ∏ m : PartIndex t 2 B, geomPrefix N (monomial m.val 1)

/-- The remaining factors from the parts omitting the distinguished first letter. -/
def shiftedTailProduct (t N B : ℕ) : P (t + 1) :=
  ∏ m : PartIndex t 2 B, geomPrefix N (shiftedTailPart m.val)

private theorem shiftedTailPart_single (i : Fin t) : shiftedTailPart (Finsupp.single i 1) = X i.succ := by
  unfold shiftedTailPart
  rw [Finsupp.degree_single, Nat.sub_self]
  change monomial (stripExponent _) (1 : ℤ) = monomial (Finsupp.single i.succ 1) 1
  congr 2
  ext j
  cases j using Fin.cases <;> simp [Finsupp.single_apply]

private theorem radialRegrade_geomPrefix (f : P (t + 1)) (N : ℕ) :
    radialRegrade t (geomPrefix N f) = geomPrefix N (radialRegrade t f) := by
  simp only [geomPrefix, map_sum, map_pow]

theorem geomProduct_separate_first (ha : 1 ≤ a) (N : ℕ) :
    (∏ m : PartIndex (t + 1) 1 a, geomPrefix N (radialRegrade t (monomial m.val 1))) =
      (∏ i : Fin (t + 1), geomPrefix N (radialRegrade t (X i))) *
        radialRegrade t (ordinaryPartProduct (t + 1) N a) := by
  rw [← Equiv.prod_comp (separateSingletons (t := t + 1) ha) (fun m =>
    geomPrefix N (radialRegrade t (monomial m.val 1))), Fintype.prod_sum_type]
  change (∏ i : Fin (t + 1), geomPrefix N (radialRegrade t (X i))) *
      (∏ m : PartIndex (t + 1) 2 a, geomPrefix N (radialRegrade t (monomial m.val 1))) = _
  simp only [ordinaryPartProduct, map_prod, radialRegrade_geomPrefix]

theorem geomProduct_separate_tail (ha : 1 ≤ a) (N : ℕ) :
    (∏ m : PartIndex t 1 a, geomPrefix N (shiftedTailPart m.val)) =
      (∏ i : Fin t, geomPrefix N (X i.succ)) * shiftedTailProduct t N a := by
  rw [← Equiv.prod_comp (separateSingletons (t := t) ha) (fun m => geomPrefix N (shiftedTailPart m.val)),
    Fintype.prod_sum_type]
  change (∏ i : Fin t, geomPrefix N (shiftedTailPart (Finsupp.single i 1))) *
      shiftedTailProduct t N a = _
  simp only [shiftedTailPart_single]

private theorem minGrade_radial_X (i : Fin (t + 1)) :
    MinGrade Finsupp.degree 1 (radialRegrade t (X i)) := by
  cases i using Fin.cases with
  | zero =>
    rw [radialRegrade_X_zero]
    change MinGrade Finsupp.degree 1 (monomial (Finsupp.single _ 1) 1)
    simpa only [Finsupp.degree_single] using (MinGrade.monomial (σ := Fin (t + 1))
      Finsupp.degree (Finsupp.single 0 1) 1)
  | succ i =>
    rw [radialRegrade_X_succ]
    have hm (j : Fin (t + 1)) : MinGrade Finsupp.degree 1 (X j) := by
      change MinGrade Finsupp.degree 1 (monomial (Finsupp.single j 1) 1)
      simpa only [Finsupp.degree_single] using (MinGrade.monomial Finsupp.degree (Finsupp.single j 1) 1)
    exact ((hm 0).mul (hm i.succ)).of_le (by decide)

theorem radialEuler_cancel (t N : ℕ) :
    AgreeThrough Finsupp.degree N (radialEuler t * ∏ i : Fin (t + 1), geomPrefix N (radialRegrade t (X i))) 1 := by
  have h := AgreeThrough.prod (univ : Finset (Fin (t + 1)))
    (fun i => (1 - radialRegrade t (X i)) * geomPrefix N (radialRegrade t (X i))) (fun _ => 1)
    (fun i _ => geomPrefix_cancel N _ (minGrade_radial_X i))
  simpa only [prod_mul_distrib, prod_const_one, radialEuler] using h

theorem tailEuler_cancel (t N : ℕ) :
    AgreeThrough Finsupp.degree N (tailEuler t * ∏ i : Fin t, geomPrefix N (X i.succ)) 1 := by
  have h (i : Fin t) : MinGrade Finsupp.degree 1 (X i.succ) := by
    change MinGrade Finsupp.degree 1 (monomial (Finsupp.single i.succ 1) 1)
    simpa only [Finsupp.degree_single] using (MinGrade.monomial Finsupp.degree (Finsupp.single i.succ 1) 1)
  have hp := AgreeThrough.prod (univ : Finset (Fin t))
    (fun i => (1 - X i.succ) * geomPrefix N (X i.succ)) (fun _ => 1)
    (fun i _ => geomPrefix_cancel N _ (h i))
  simpa only [prod_mul_distrib, prod_const_one, tailEuler] using hp

/-- The finite shifted coefficient with both kinds of singleton removed. -/
theorem coeff_nonemptyParts_cancel_singletons (μ : Fin (t + 1) → ℕ) (ha : 2 ≤ a)
    (hn : n ≤ ∑ i, μ i)
    (hshort : ((∑ i, μ i) - n) + (∑ i : Fin t, μ i.succ) ≤ n) :
    (((∏ i : Fin (t + 1), (1 - X i)) * PowerSeries.coeff n (nonemptyParts (t + 1) a) *
      stripAlternant (weightStaircase (t + 1))).coeff (stripExponent (youngShifted μ))) =
      (radialRegrade t (ordinaryPartProduct (t + 1) n (a - 1)) * shiftedTailProduct t n a *
        tailAlternant t).coeff (shiftedReadExponent n μ) := by
  rw [coeff_nonemptyParts_drop_count μ (by omega) hn hshort, geomProduct_split,
    geomProduct_separate_first (by omega), geomProduct_separate_tail (by omega)]
  let C₁ := ∏ i : Fin (t + 1), geomPrefix n (radialRegrade t (X i))
  let C₂ := ∏ i : Fin t, geomPrefix n (X i.succ)
  let S := radialRegrade t (ordinaryPartProduct (t + 1) n (a - 1)) * shiftedTailProduct t n a
  let D := ∑ i : Fin t, weightStaircase t i
  have hR : AgreeThrough Finsupp.degree n S S := fun _ _ => rfl
  have hΔ : MinGrade Finsupp.degree D (tailAlternant t) := by
    intro e he
    exact ((IsHomogeneous.rename_isHomogeneous_iff (Fin.succ_injective t)).2
      (stripAlternant_isHomogeneous (weightStaircase t))).coeff_eq_zero he.ne
  have he : Finsupp.degree (shiftedReadExponent n μ) ≤ n + D := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
    simp only [shiftedReadExponent, stripExponent_apply, Fin.cons_zero, Fin.cons_succ,
      youngShifted, sum_add_distrib]
    omega
  have h := (((radialEuler_cancel t n).mul (tailEuler_cancel t n)).mul hR).mul_with_minGrade hΔ he
  change ((radialEuler t * C₁ * (tailEuler t * C₂) * S) * tailAlternant t).coeff _ =
    (1 * 1 * S * tailAlternant t).coeff _ at h
  simp only [mul_one, one_mul] at h
  have hf : radialEuler t * tailEuler t *
      ((C₁ * radialRegrade t (ordinaryPartProduct (t + 1) n (a - 1))) *
        (C₂ * shiftedTailProduct t n a)) = radialEuler t * C₁ * (tailEuler t * C₂) * S := by
    dsimp [S]
    ring
  rw [hf]
  exact h

end
end Foulkes.FixedScale.Parts
