import Foulkes.Parts.LeadingWordEigen
import Foulkes.Parts.RowChartRank

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite OAI.Problem346.FiniteCharacter

noncomputable section

variable {n t d : ℕ}

def splitLeadingRowLinear (n t : ℕ) : RowPolynomial ℂ (n + 1) t ≃ₗ[ℂ] LeadingRowTarget n t where
  toAddEquiv := (splitLeadingRow n t).toAddEquiv
  map_smul' c p := by
    change splitLeadingRow n t (c • p) = c • splitLeadingRow n t p
    have hc : algebraMap ℂ (LeadingRowTarget n t) c = C (C c) := rfl
    rw [smul_eq_C_mul, map_mul, splitLeadingRow_C, Algebra.smul_def, hc]

/-- The rank of top-row restriction is bounded by the first source shell
with all nonsingleton power-sum letters available. -/
theorem rowChartLeading_finrank_le_shell (hn : 0 < n) (d : ℕ)
    (l : Fin t → ℕ) (hl : Antitone l) :
    (Module.finrank ℂ (rowChartLeading (n + 1) d l 0).range : ℤ) ≤
      (hAdams t 1 d * E t (∑ j, l j) * stripAlternant (weightStaircase t)).coeff
        (stripExponent (youngShifted l)) := by
  let B := ∑ j, l j
  let R := (rowChartLeading (n + 1) d l 0).range
  let T := (leadingWordEval n t d B).comp (leadingHighestInclude d B l)
  let U := R.map (splitLeadingRowLinear n t).toLinearMap
  have hsub : U ≤ T.range := by
    rintro _ ⟨_, ⟨p,rfl⟩,rfl⟩
    change splitLeadingRow n t (weightedHomogeneousComponent (rowWeight 0) d p.val) ∈ T.range
    rw [← rowDegreePart_eq_weightedHomogeneousComponent]
    exact leadingWordEval_highest_mem_range l _
      (splitLeadingRow_top_mem_wordRange hn l p.val p.property)
      (fun z => splitLeadingRow_top_diagonal_eigen l p.val p.property z)
      (fun A hA hd => splitLeadingRow_top_columnFixed l p.val p.property A hA hd)
  have hr : Module.finrank ℂ R ≤ Module.finrank ℂ (LeadingHighestProduct d B l) := by
    rw [← (splitLeadingRowLinear n t).finrank_map_eq R]
    exact (Submodule.finrank_mono hsub).trans (LinearMap.finrank_range_le T)
  rw [Module.finrank_pi_fintype] at hr
  rw [coeff_hAdams_mul_E_eq_sum_profiles t d B l (Nat.le_add_right _ _)]
  change (Module.finrank ℂ R : ℤ) ≤
    ∑ c : LeadingProfile B,
      (orbitPolynomial (LeadingGroup d c) t * stripAlternant (weightStaircase t)).coeff
        (stripExponent (youngShifted l))
  simp_rw [coeff_orbitPolynomial_eq_finrank_highest_any _ l hl]
  exact_mod_cast hr

private theorem rowChartLeading_finrank_cast {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (d : ℕ) (l : Fin t → ℕ) (i : Fin n₁) :
    Module.finrank ℂ (rowChartLeading n₂ d l (Fin.cast h i)).range =
      Module.finrank ℂ (rowChartLeading n₁ d l i).range := by
  subst n₂
  rfl

/-- The top-row restriction is bounded by the Weyl coefficient of the unrestricted first shell. -/
theorem sourceShells_le_firstShellCoefficient {r : ℕ} (x : Configuration r) (hx : x.Legal)
    (j : ℕ) (hj : x.a ≤ j) :
    sourceShells x j ≤ ((hAdams (r + 2) 1 (j + 1) * E (r + 2) x.tailSize *
      stripAlternant (weightStaircase (r + 2))).coeff (stripExponent (youngShifted (fun i => x.rows i.succ))) : ℝ) := by
  let l : Fin (r + 2) → ℕ := fun i => x.rows i.succ
  have hl : Antitone l := fun _ _ h => x.sorted (Fin.succ_le_succ_iff.mpr h)
  let n := x.a - 1
  have ha : n + 1 = x.a := Nat.sub_add_cancel (by have := x.a_ge_two; omega)
  have hn : 0 < n := by have := x.a_ge_two; omega
  have hRank := rowChartLeading_finrank_le_shell hn (j + 1) l hl
  unfold sourceShells
  rw [← T_shells x hx j hj, sourceIncrement_eq_rowChartLeading_finrank x hx j hj (Fin.cast ha 0),
    rowChartLeading_finrank_cast]
  exact_mod_cast hRank

/-- The horizontal predecessors pay for the source shell, as in the first Pieri bound. -/
theorem sourceShells_le_horizontal_sum {r : ℕ} (x : Configuration r) (hx : x.Legal)
    (j : ℕ) (hj : x.a ≤ j) :
    sourceShells x j ≤ ∑ ρ ∈ horizontalPredecessors (fun i => x.rows i.succ) (j + 1),
      (((E (r + 2) x.tailSize * stripAlternant (weightStaircase (r + 2))).coeff
        (stripExponent (youngShifted ρ))) : ℝ) := by
  have hμ : Antitone (fun i : Fin (r + 2) => x.rows i.succ) :=
    fun _ _ h => x.sorted (Fin.succ_le_succ_iff.mpr h)
  refine (sourceShells_le_firstShellCoefficient x hx j hj).trans_eq ?_
  rw [mul_assoc,coeff_hAdams_mul_symmetric_predecessors _ (E_isSymmetric _ _) _ hμ,Int.cast_sum]

/-- The exact upper bound on source shells. -/
theorem sourceShells_le_commonTerm {r : ℕ} (x : Configuration r) (hx : x.Legal)
    (j : ℕ) (hj : x.a ≤ j) (hm : j < x.second) : sourceShells x j ≤ commonTerm x j :=
  (sourceShells_le_firstShellCoefficient x hx j hj).trans (coeff_hAdams_mul_E_le_commonTerm x j hm)

end
end Foulkes.FixedScale.Parts
