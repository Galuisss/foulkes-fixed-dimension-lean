import Foulkes.Parts.RowChartModel
import Foulkes.FixedScale.Increments

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {n d t : ℕ}

/-- The polynomial chart at a smaller degree cap embeds in every larger cap. -/
theorem rowChartSpace_mono (tail : Fin t → ℕ) {b : ℕ} (h : d ≤ b) :
    rowChartSpace n d tail ≤ rowChartSpace n b tail := by
  rintro p ⟨hg,hrow,hS,hA⟩
  exact ⟨hg,fun e he i => (hrow e he i).trans h,hS,hA⟩

/-- The top degree in a distinguished row, restricted to a highest-weight chart. -/
def rowChartLeading (n d : ℕ) (tail : Fin t → ℕ) (j : Fin n) :
    ↥(rowChartSpace n d tail) →ₗ[ℂ] RowPolynomial ℂ n t :=
  (weightedHomogeneousComponent (rowWeight j) d).comp (rowChartSpace n d tail).subtype

private theorem rowWeight_mapDomain_swap (e : Fin n × Fin t →₀ ℕ) (i j : Fin n) :
    (Finsupp.mapDomain (rowPermutation (Equiv.swap i j)) e).weight (rowWeight j) =
      e.weight (rowWeight i) := by
  rw [rowWeight_eq_rowSum, rowWeight_eq_rowSum]
  apply sum_congr rfl
  intro k _
  let τ : Equiv.Perm (Fin n) := Equiv.swap i j
  let g : Equiv.Perm (Fin n × Fin t) := Equiv.prodCongr τ (Equiv.refl _)
  change Finsupp.mapDomain g e (j,k) = e (i,k)
  rw [Finsupp.mapDomain_equiv_apply]
  change e (τ.symm j,k) = e (i,k)
  simp [τ]

/-- On row-symmetric polynomials, a zero top component in one row drops the
degree cap in all rows. -/
theorem rowChartLeading_ker (tail : Fin t → ℕ) (j : Fin n) :
    (rowChartLeading n (d + 1) tail j).ker =
      (rowChartSpace n d tail).comap (rowChartSpace n (d + 1) tail).subtype := by
  ext p
  change weightedHomogeneousComponent (rowWeight j) (d + 1) p.val = 0 ↔ p.val ∈ rowChartSpace n d tail
  rw [← rowDegreePart_eq_weightedHomogeneousComponent, rowDegreePart_eq_zero_iff j (d + 1) p.val
    (fun e he => p.property.2.1 e he j)]
  constructor
  · intro h
    obtain ⟨hw,hcap,hsym,hA⟩ := p.property
    refine ⟨hw,fun e he i => ?_,hsym,hA⟩
    let τ : Equiv.Perm (Fin n) := Equiv.swap i j
    let g : Equiv.Perm (Fin n × Fin t) := Equiv.prodCongr τ (Equiv.refl _)
    let e' := Finsupp.mapDomain g e
    have hrename : rename g p.val = p.val := hsym τ
    have hcoeff := coeff_rename_mapDomain g g.injective p.val e
    rw [hrename] at hcoeff
    have he' : e' ∈ p.val.support := mem_support_iff.2 (hcoeff.trans_ne (mem_support_iff.1 he))
    have heq : e'.weight (rowWeight j) = e.weight (rowWeight i) := rowWeight_mapDomain_swap e i j
    rw [← heq]
    exact Nat.lt_succ_iff.1 (h e' he')
  · intro h e he
    exact Nat.lt_succ_of_le (h.2.1 e he j)

/-- Rank of leading-row restriction is the difference of the two chart dimensions. -/
theorem rowChartLeading_finrank (tail : Fin t → ℕ) (j : Fin n)
    [FiniteDimensional ℂ ↥(rowChartSpace n (d + 1) tail)] :
    Module.finrank ℂ (rowChartLeading n (d + 1) tail j).range +
      Module.finrank ℂ ↥(rowChartSpace n d tail) =
      Module.finrank ℂ ↥(rowChartSpace n (d + 1) tail) := by
  have h := (rowChartLeading n (d + 1) tail j).finrank_range_add_finrank_ker
  rw [rowChartLeading_ker] at h
  exact (congrArg (fun k => _ + k)
    (Submodule.comapSubtypeEquivOfLe (rowChartSpace_mono (n := n) tail
      (Nat.le_succ d))).finrank_eq).symm.trans h

/-- The actual source increment is the rank of top-row restriction in the affine model. -/
theorem sourceIncrement_eq_rowChartLeading_finrank {r : ℕ} (x : Configuration r) (hx : x.Legal)
    (j : ℕ) (hj : x.a ≤ j) (i : Fin x.a) :
    x.T j = (Module.finrank ℂ (rowChartLeading x.a (j + 1) (fun k : Fin (r + 2) => x.rows k.succ) i).range : ℝ) := by
  let tail : Fin (r + 2) → ℕ := fun k => x.rows k.succ
  let l := x.trimmed x.a j
  let l' := x.trimmed x.a (j + 1)
  obtain ⟨hl,hs⟩ := x.trimmed_data hx le_rfl hj
  obtain ⟨hl',hs'⟩ := x.trimmed_data hx le_rfl (hj.trans (Nat.le_succ j))
  let eqv := rowChartLinearEquiv x.a (j + 1) l' hs'
  have : FiniteDimensional ℂ ↥(rowChartSpace x.a (j + 1) tail) :=
    Module.Finite.of_surjective eqv.toLinearMap eqv.surjective
  have he := rowChartLeading_finrank (d := j) tail i
  have hh := congrArg (fun k : ℕ => (k : ℝ)) he
  push_cast at hh
  rw [Configuration.T, Configuration.M, Configuration.M,
    schurMultiplicity_eq_rowChart_finrank _ _ l' hl' hs',
    schurMultiplicity_eq_rowChart_finrank _ _ l hl hs]
  change (Module.finrank ℂ ↥(rowChartSpace x.a (j + 1) tail) : ℝ) -
    (Module.finrank ℂ ↥(rowChartSpace x.a j tail) : ℝ) = _
  linarith only [hh]

end
end Foulkes.FixedScale.Parts
