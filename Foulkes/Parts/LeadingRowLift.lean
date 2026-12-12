import Foulkes.Parts.LeadingRowImage
import Foulkes.Parts.CenteredEquivariance

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

noncomputable section

variable {n t : ℕ} {L : Type*} [Field L]

private def splitRowExponent (e : Fin (n + 1) × Fin t →₀ ℕ) :
    (Fin t →₀ ℕ) × (Fin n × Fin t →₀ ℕ) :=
  Finsupp.sumFinsuppAddEquivProdFinsupp (Finsupp.mapDomain (rowSplitIndex n t) e)

@[simp] private theorem splitRowExponent_fst_apply (e : Fin (n + 1) × Fin t →₀ ℕ) (j : Fin t) :
    (splitRowExponent e).1 j = e (0,j) := by
  rw [splitRowExponent, Finsupp.fst_sumFinsuppAddEquivProdFinsupp, Finsupp.mapDomain_equiv_apply]
  rfl

@[simp] private theorem splitRowExponent_snd_apply (e : Fin (n + 1) × Fin t →₀ ℕ) (p : Fin n × Fin t) :
    (splitRowExponent e).2 p = e (p.1.succ,p.2) := by
  rw [splitRowExponent, Finsupp.snd_sumFinsuppAddEquivProdFinsupp, Finsupp.mapDomain_equiv_apply]
  rfl

private theorem splitRowExponent_fst_degree (e : Fin (n + 1) × Fin t →₀ ℕ) :
    (splitRowExponent e).1.degree = e.weight (rowWeight 0) := by
  rw [Finsupp.degree_eq_sum, rowWeight_eq_rowSum]
  simp only [splitRowExponent_fst_apply]

private theorem splitRowExponent_snd_degree_le (e : Fin (n + 1) × Fin t →₀ ℕ) :
    (splitRowExponent e).2.degree ≤ e.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum,
    Fintype.sum_prod_type' (f := fun i j => (splitRowExponent e).2 (i,j)),
    Fintype.sum_prod_type' (f := fun i j => e (i,j)), Fin.sum_univ_succ (fun i => ∑ j, e (i,j))]
  simp only [splitRowExponent_snd_apply]
  exact Nat.le_add_left _ _

private theorem splitRowExponent_columnWeight (e : Fin (n + 1) × Fin t →₀ ℕ) :
    (splitRowExponent e).1 + (splitRowExponent e).2.weight (columnWeight n t) =
      e.weight (columnWeight (n + 1) t) := by
  ext j
  rw [Finsupp.add_apply, splitRowExponent_fst_apply, columnWeight_eq_columnSum, columnWeight_eq_columnSum,
    Fin.sum_univ_succ]
  simp only [splitRowExponent_snd_apply]

private theorem splitLeadingRow_monomial (e : Fin (n + 1) × Fin t →₀ ℕ) (c : L) :
    splitLeadingRow n t (monomial e c) = monomial (splitRowExponent e).1 (monomial (splitRowExponent e).2 c) := by
  rw [splitLeadingRow, RingEquiv.trans_apply]
  change sumRingEquiv L _ _ (rename (rowSplitIndex n t) (monomial e c)) = _
  rw [rename_monomial, sumRingEquiv, RingEquiv.trans_apply]
  simp only [← single_eq_monomial, AddMonoidAlgebra.mapDomainRingEquiv_single]
  exact AddMonoidAlgebra.curryRingEquiv_single _ _ _

private theorem splitLeadingRow_coeff_totalDegree (p : RowPolynomial L (n + 1) t) (e : Fin t →₀ ℕ) :
    ((splitLeadingRow n t p).coeff e).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, splitLeadingRow_monomial, coeff_sum, coeff_monomial]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro m hm
  split
  · exact (totalDegree_monomial_le _ _).trans ((splitRowExponent_snd_degree_le m).trans (le_totalDegree hm))
  · simp

theorem splitLeadingRow_coeff_isColumnHomogeneous (p : RowPolynomial L (n + 1) t)
    (μ α : Fin t →₀ ℕ) (hp : p.IsWeightedHomogeneous (columnWeight (n + 1) t) μ) :
    ((splitLeadingRow n t p).coeff α).IsWeightedHomogeneous (columnWeight n t) (μ - α) := by
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, splitLeadingRow_monomial, coeff_sum, coeff_monomial]
  apply IsWeightedHomogeneous.sum
  intro m hm
  split_ifs with hα
  · apply isWeightedHomogeneous_monomial
    have he := splitRowExponent_columnWeight m
    rw [hp (mem_support_iff.1 hm), hα] at he
    rw [← he]
    ext j
    exact (Nat.add_sub_cancel_left (α j) _).symm
  · exact isWeightedHomogeneous_zero _ _ _

theorem splitLeadingRow_top_isHomogeneous (p : RowPolynomial L (n + 1) t) (d : ℕ) :
    (splitLeadingRow n t (rowDegreePart 0 d p)).IsHomogeneous d := by
  let q := rowDegreePart 0 d p
  have hq : q.IsWeightedHomogeneous (rowWeight 0) d := by
    change (rowDegreePart 0 d p).IsWeightedHomogeneous (rowWeight 0) d
    rw [rowDegreePart_eq_weightedHomogeneousComponent]
    exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
  change (splitLeadingRow n t q).IsHomogeneous d
  conv_lhs => rw [q.as_sum]
  simp only [map_sum, splitLeadingRow_monomial]
  apply IsHomogeneous.sum
  intro m hm
  exact isHomogeneous_monomial _ ((splitRowExponent_fst_degree m).trans (hq (mem_support_iff.1 hm)))

private theorem rowChartSpace_totalDegree_le {d : ℕ} (tail : Fin t → ℕ)
    (p : RowPolynomial ℂ (n + 1) t) (hp : p ∈ rowChartSpace (n + 1) d tail) :
    p.totalDegree ≤ ∑ j, tail j := by
  unfold totalDegree
  refine Finset.sup_le fun e he => le_of_eq ?_
  have h : e.weight (columnWeight (n + 1) t) = stripExponent tail := hp.1 (mem_support_iff.1 he)
  have heq (j : Fin t) : (∑ i, e (i,j)) = tail j := by
    have hj := congrArg (fun m : Fin t →₀ ℕ => m j) h
    rw [columnWeight_eq_columnSum, stripExponent_apply] at hj
    exact hj
  change e.degree = _
  rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type' (f := fun i j => e (i,j)), sum_comm]
  exact sum_congr rfl (fun j _ => heq j)

/-- A formal polynomial in the distinguished row and the nonsingleton power-sum letters. -/
abbrev LeadingRowSource (t B : ℕ) := MvPolynomial (Fin t) (MvPolynomial (PartIndex t 2 B) ℂ)

/-- Evaluate the nonsingleton letters at the centered power sums in all other rows. -/
def leadingRowEval (n t B : ℕ) : LeadingRowSource t B →+* MvPolynomial (Fin t) (RowPolynomial ℂ n t) :=
  map (aeval (centeredPowerSum n t B)).toRingHom

/-- The leading component of a highest-weight chart lifts to a polynomial
of degree d in the distinguished row, with formal centered-power-sum coefficients. -/
theorem splitLeadingRow_top_has_centered_lift {d : ℕ} (hn : 0 < n) (tail : Fin t → ℕ)
    (p : RowPolynomial ℂ (n + 1) t) (hp : p ∈ rowChartSpace (n + 1) d tail) :
    let B := ∑ j, tail j
    ∃ F : LeadingRowSource t B, F.IsHomogeneous d ∧
      leadingRowEval n t B F = splitLeadingRow n t (rowDegreePart 0 d p) := by
  dsimp only
  let B := ∑ j, tail j
  let q := splitLeadingRow n t (rowDegreePart 0 d p)
  have hq : q.IsHomogeneous d := splitLeadingRow_top_isHomogeneous p d
  have hP : (rowDegreePart 0 d p).totalDegree ≤ B := by
    apply le_trans _ (rowChartSpace_totalDegree_le tail p hp)
    apply totalDegree_le_of_support_subset
    rw [rowDegreePart_eq_weightedHomogeneousComponent, support_weightedHomogeneousComponent]
    exact filter_subset _ _
  have he (e : Fin t →₀ ℕ) : ∃ f : MvPolynomial (PartIndex t 2 B) ℂ,
      aeval (centeredPowerSum n t B) f = q.coeff e := by
    have hg := splitLeadingRow_top_coeff_mem_centered hn tail p hp e B
      ((splitLeadingRow_coeff_totalDegree (rowDegreePart 0 d p) e).trans hP)
    have hh : {q : RowPolynomial ℂ n t | ∃ m : Fin t →₀ ℕ, 2 ≤ m.degree ∧ m.degree ≤ B ∧
        q = centerRows n t (rowPowerSum n m)} = Set.range (centeredPowerSum (L := ℂ) n t B) := by
      ext z
      constructor
      · rintro ⟨m,hm,hB,rfl⟩
        exact ⟨⟨m,hm,hB⟩,rfl⟩
      · rintro ⟨m,rfl⟩
        exact ⟨m.val,m.property.1,m.property.2,rfl⟩
    change q.coeff e ∈ _ at hg
    rw [hh, ← aeval_range (centeredPowerSum (L := ℂ) n t B)] at hg
    exact (AlgHom.mem_range _).1 hg
  choose f hf using he
  refine ⟨∑ e ∈ q.support, monomial e (f e), ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro e he
    apply isHomogeneous_monomial
    rw [Finsupp.degree_eq_weight_one]
    exact hq (mem_support_iff.1 he)
  · change leadingRowEval n t B _ = q
    unfold leadingRowEval
    rw [map_sum]
    conv_rhs => rw [q.as_sum]
    apply sum_congr rfl
    intro e _
    rw [map_monomial]
    exact congrArg (monomial e) (hf e)

/-- The centered-power-sum lift of each top-row coefficient preserves its residual column content. -/
theorem splitLeadingRow_top_has_multigraded_coeff_lift {d : ℕ} (hn : 0 < n) (tail : Fin t → ℕ)
    (p : RowPolynomial ℂ (n + 1) t) (hp : p ∈ rowChartSpace (n + 1) d tail) :
    let B := ∑ j, tail j
    let q := splitLeadingRow n t (rowDegreePart 0 d p)
    ∃ f : (Fin t →₀ ℕ) → MvPolynomial (PartIndex t 2 B) ℂ,
      (∀ α, (f α).IsWeightedHomogeneous (fun e => e.val) (stripExponent tail - α)) ∧
      q = ∑ α ∈ q.support, monomial α (aeval (centeredPowerSum n t B) (f α)) := by
  dsimp only
  let B := ∑ j, tail j
  let q := splitLeadingRow n t (rowDegreePart 0 d p)
  have htop : (rowDegreePart 0 d p).support ⊆ p.support := by
    rw [rowDegreePart_eq_weightedHomogeneousComponent, support_weightedHomogeneousComponent]
    exact filter_subset _ _
  have hP : (rowDegreePart 0 d p).totalDegree ≤ B :=
    (totalDegree_le_of_support_subset htop).trans (rowChartSpace_totalDegree_le tail p hp)
  have htopColumn : (rowDegreePart 0 d p).IsWeightedHomogeneous (columnWeight (n + 1) t) (stripExponent tail) :=
    fun _ he => hp.1 (mem_support_iff.1 (htop (mem_support_iff.2 he)))
  have he (α : Fin t →₀ ℕ) : ∃ f : MvPolynomial (PartIndex t 2 B) ℂ,
      f.IsWeightedHomogeneous (fun e => e.val) (stripExponent tail - α) ∧
      aeval (centeredPowerSum n t B) f = q.coeff α :=
    centered_rowInvariant_exists_multigraded_lift hn (q.coeff α) _
      (splitLeadingRow_coeff_isColumnHomogeneous _ _ _ htopColumn)
      (splitLeadingRow_top_coeff_invariant tail p hp α).1
      (splitLeadingRow_top_coeff_invariant tail p hp α).2
      ((splitLeadingRow_coeff_totalDegree (rowDegreePart 0 d p) α).trans hP)
  choose f hf using he
  refine ⟨f,fun α => (hf α).1, ?_⟩
  change q = ∑ α ∈ q.support, monomial α (aeval (centeredPowerSum n t B) (f α))
  conv_lhs => rw [q.as_sum]
  exact sum_congr rfl (fun α _ => congrArg (monomial α) (hf α).2.symm)

end
end Foulkes.FixedScale.Parts
