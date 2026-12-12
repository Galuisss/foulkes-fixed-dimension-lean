import Foulkes.Parts.RowChartInjective

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {n d t : ℕ}

private def sigmaFibreEquiv (c : Fin (t + 1) → ℕ) (j : Fin (t + 1)) :
    {p : Σ j, Fin (c j) // p.1 = j} ≃ Fin (c j) where
  toFun p := p.property ▸ p.val.2
  invFun p := ⟨⟨j,p⟩,rfl⟩
  left_inv := by rintro ⟨⟨i,p⟩,h⟩; cases h; rfl
  right_inv _ := rfl

private theorem contentColouring_exists (c : Fin (t + 1) → ℕ) (hc : ∑ j, c j = d) :
    Nonempty (ContentColourings (Fin d) (Fin (t + 1)) c) := by
  let S := Σ j, Fin (c j)
  let e : Fin d ≃ S := Fintype.equivOfCardEq (by simp [S, hc])
  refine ⟨⟨fun i => (e i).1, fun j => ?_⟩⟩
  exact (Nat.card_congr ((e.subtypeEquiv (fun _ => Iff.rfl)).trans (sigmaFibreEquiv c j))).trans (by simp)

theorem rowWeight_eq_rowSum (m : Fin n × Fin t →₀ ℕ) (i : Fin n) :
    m.weight (rowWeight i) = ∑ j, m (i,j) := by
  rw [Finsupp.weight_eq_sum, Fintype.sum_prod_type' (f := fun k j => m (k,j) • rowWeight i (k,j)),
    sum_eq_single i]
  · simp [rowWeight]
  · intro k _ hk
    simp [rowWeight, hk]
  · simp

theorem columnWeight_eq_columnSum (m : Fin n × Fin t →₀ ℕ) (j : Fin t) :
    (m.weight (columnWeight n t)) j = ∑ i, m (i,j) := by
  rw [Finsupp.weight_eq_sum, Finsupp.finsetSum_apply,
    Fintype.sum_prod_type' (f := fun i k => (m (i,k) • columnWeight n t (i,k)) j)]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_eq_single j]
  · simp [columnWeight, Finsupp.smul_single]
  · intro k _ hk
    simp [columnWeight, Finsupp.smul_single, Ne.symm hk]
  · simp

/-- Exponents of the prescribed column content within the row cap arise from an actual word. -/
theorem exists_word_of_rowColumnSums (l : Fin (t + 1) → ℕ) (hsize : ∑ j, l j = n * d)
    (e : Fin n × Fin t →₀ ℕ) (hrow : ∀ i, e.weight (rowWeight i) ≤ d)
    (hcol : e.weight (columnWeight n t) = Foulkes.Finite.stripExponent (fun j : Fin t => l j.succ)) :
    ∃ w : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l, chartExponent w.val = e := by
  let k (i : Fin n) : Fin (t + 1) → ℕ := Fin.cons (d - ∑ j, e (i,j)) (fun j => e (i,j))
  have hk (i : Fin n) : (∑ j, k i j) = d := by
    have he := hrow i
    rw [rowWeight_eq_rowSum] at he
    rw [Fin.sum_univ_succ]
    exact Nat.sub_add_cancel he
  let w (i : Fin n) := Classical.choice (contentColouring_exists (k i) (hk i))
  let u : PositionColourings (Fin n × Fin d) (Fin (t + 1)) := fun p => (w p.1).val p.2
  have hu' (j : Fin t) : colouringContent u j.succ = l j.succ := by
    let E : {p : Fin n × Fin d // u p = j.succ} ≃
        Σ i : Fin n, {p : Fin d // (w i).val p = j.succ} :=
      { toFun := fun p => ⟨p.val.1,⟨p.val.2,p.property⟩⟩
        invFun := fun p => ⟨(p.1,p.2.val),p.2.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hu : colouringContent u j.succ = ∑ i : Fin n, colouringContent (w i).val j.succ := by
      rw [colouringContent, Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_sigma]
      exact sum_congr rfl (fun i _ => Nat.card_eq_fintype_card.symm)
    rw [hu]
    simp_rw [fun i => (w i).property j.succ]
    change (∑ i, e (i,j)) = l j.succ
    rw [← columnWeight_eq_columnSum, hcol, Foulkes.Finite.stripExponent_apply]
  have hu : ∀ j, colouringContent u j = l j := by
    intro j
    cases j using Fin.cases with
    | zero =>
      have hh := colouringContent_total u
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← hsize, Fin.sum_univ_succ, Fin.sum_univ_succ,
        sum_congr rfl (fun i _ => hu' i)] at hh
      exact Nat.add_right_cancel hh
    | succ j => exact hu' j
  refine ⟨⟨u,hu⟩, ?_⟩
  ext ⟨i,j⟩
  rw [chartExponent_apply]
  exact (w i).property j.succ

private def chartFibre (l : Fin (t + 1) → ℕ) (e : Fin n × Fin t →₀ ℕ) :
    Finset (ContentColourings (Fin n × Fin d) (Fin (t + 1)) l) :=
  univ.filter (fun w => chartExponent w.val = e)

private def liftChartMonomial (l : Fin (t + 1) → ℕ) (e : Fin n × Fin t →₀ ℕ) (a : ℂ) :
    ContentColourings (Fin n × Fin d) (Fin (t + 1)) l →₀ ℂ :=
  Finsupp.equivFunOnFinite.symm (fun w => if chartExponent w.val = e then
    a / ((chartFibre (d := d) l e).card : ℂ) else 0)

private theorem chartExponent_gridInnerPerm (τ : Fin n → Equiv.Perm (Fin d))
    (w : PositionColourings (Fin n × Fin d) (Fin (t + 1))) :
    chartExponent (gridInnerPerm τ • w) = chartExponent w := by
  ext ⟨i,j⟩
  rw [chartExponent_apply, chartExponent_apply]
  exact colouringContent_smul (τ i) (fun h : Fin d => w (i,h)) j.succ

private theorem liftChartMonomial_inner (l : Fin (t + 1) → ℕ) (e : Fin n × Fin t →₀ ℕ) (a : ℂ)
    (τ : Fin n → Equiv.Perm (Fin d)) :
    Y (Fin n × Fin d) l (gridInnerPerm τ) (liftChartMonomial (d := d) l e a) =
      liftChartMonomial l e a := by
  let g := gridInnerPerm τ
  ext u : 1
  obtain ⟨w,rfl⟩ := (MulAction.bijective g).surjective u
  change Finsupp.mapDomain (g • ·) (liftChartMonomial (d := d) l e a) (g • w) = _
  rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective g)]
  change (if chartExponent w.val = e then a / ((chartFibre (d := d) l e).card : ℂ) else 0) =
    if chartExponent (g • w.val) = e then a / ((chartFibre (d := d) l e).card : ℂ) else 0
  rw [chartExponent_gridInnerPerm]

private theorem rowChart_liftChartMonomial (l : Fin (t + 1) → ℕ) (e : Fin n × Fin t →₀ ℕ) (a : ℂ)
    (h : ∃ w : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l, chartExponent w.val = e) :
    rowChart n d l (liftChartMonomial l e a) = monomial e a := by
  obtain ⟨w,hw⟩ := h
  let N := (chartFibre (d := d) l e).card
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ⟨w,by simp [chartFibre, hw]⟩).ne'
  rw [rowChart_apply]
  calc
    _ = ∑ x : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l,
        if chartExponent x.val = e then monomial e (a / (N : ℂ)) else 0 := by
      apply sum_congr rfl
      intro x _
      change C (if chartExponent x.val = e then a / (N : ℂ) else 0) * wordRowChart x.val = _
      split_ifs with hx
      · rw [wordRowChart_eq_monomial, hx, C_mul_monomial, mul_one]
      · rw [C_0, zero_mul]
    _ = _ := by
      rw [← sum_filter, sum_const]
      change N • monomial e (a / (N : ℂ)) = monomial e a
      rw [← map_nsmul, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hN]

/-- In prescribed column content, the chart surjects onto the row-bounded
polynomials from vectors invariant under within-row permutations. -/
theorem rowChart_surjective_inner (l : Fin (t + 1) → ℕ) (hsize : ∑ j, l j = n * d)
    (p : RowPolynomial ℂ n t)
    (hrow : ∀ e ∈ p.support, ∀ i, e.weight (rowWeight i) ≤ d)
    (hcol : p.IsWeightedHomogeneous (columnWeight n t) (Foulkes.Finite.stripExponent (fun j : Fin t => l j.succ))) :
    ∃ v : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l →₀ ℂ,
      rowChart n d l v = p ∧ ∀ τ : Fin n → Equiv.Perm (Fin d), Y (Fin n × Fin d) l (gridInnerPerm τ) v = v := by
  refine ⟨∑ e ∈ p.support, liftChartMonomial l e (p.coeff e), ?_, ?_⟩
  · rw [map_sum]
    conv_rhs => rw [p.as_sum]
    apply sum_congr rfl
    intro e he
    exact rowChart_liftChartMonomial l e (p.coeff e)
      (exists_word_of_rowColumnSums l hsize e (hrow e he) (hcol (mem_support_iff.1 he)))
  · intro τ
    rw [map_sum]
    exact sum_congr rfl fun e _ => liftChartMonomial_inner l e (p.coeff e) τ

end
end Foulkes.FixedScale.Parts
