import Foulkes.Parts.LeadingWordSpace

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite OAI.Problem346.FiniteCharacter

noncomputable section

variable {n t d B : ℕ}

private def leadingWordSingle (c : LeadingProfile B)
    (w : PositionColourings (LeadingSlots d c) (Fin t)) : LeadingWordSpace t d B :=
  PiLp.single (β := fun c : LeadingProfile B => WordEuclidean (LeadingSlots d c) t)
    2 c (PiLp.single (β := fun _ : PositionColourings (LeadingSlots d c) (Fin t) => ℂ) 2 w 1)

private theorem leadingWordEval_single (c : LeadingProfile B)
    (w : PositionColourings (LeadingSlots d c) (Fin t)) :
    leadingWordEval n t d B (leadingWordSingle c w) = leadingProfileEval n t d B (profileMonomial w) := by
  rw [leadingWordEval_apply, sum_eq_single c, leadingWordSingle, PiLp.single_eq_same]
  · rw [leadingProfileWordEval, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [profileLinear_apply]
    congr 1
    rw [sum_eq_single w]
    · rw [PiLp.single_eq_same, one_smul]
    · intro u _ hu
      rw [PiLp.single_eq_of_ne _ hu, zero_smul]
    · simp
  · intro c' _ hc
    rw [leadingWordSingle, PiLp.single_eq_of_ne _ hc, map_zero]
  · simp

private theorem leadingProfileEval_specialization (p : ProfilePolynomial t (leadingProfileWidths d B)) :
    leadingProfileEval n t d B p = leadingRowEval n t B (leadingProfileSpecialization d B p) := rfl

private theorem leadingRowEval_monomial (α : Fin t →₀ ℕ) (e : PartIndex t 2 B →₀ ℕ) :
    leadingRowEval n t B (monomial α (monomial e (1 : ℂ))) =
      monomial α (aeval (centeredPowerSum n t B) (monomial e (1 : ℂ))) :=
  map_monomial _ _ _

private theorem leadingWordEval_monomial_one_mem_range (α : Fin t →₀ ℕ) (ha : α.degree = d)
    (e : PartIndex t 2 B →₀ ℕ) (he : e.degree ≤ B) :
    monomial α (aeval (centeredPowerSum n t B) (monomial e (1 : ℂ))) ∈ (leadingWordEval n t d B).range := by
  obtain ⟨c,w,hw⟩ := leadingProfileSpecialization_exists_word α ha e he
  apply LinearMap.mem_range.mpr
  refine ⟨leadingWordSingle (t := t) (d := d) c w,?_⟩
  exact (leadingWordEval_single (n := n) c w).trans
    ((leadingProfileEval_specialization _).trans
      ((congrArg (leadingRowEval n t B) hw).trans (leadingRowEval_monomial (n := n) α e)))

theorem leadingWordEval_monomial_mem_range (α : Fin t →₀ ℕ) (ha : α.degree = d)
    (e : PartIndex t 2 B →₀ ℕ) (he : e.degree ≤ B) (a : ℂ) :
    monomial α (aeval (centeredPowerSum n t B) (monomial e a)) ∈ (leadingWordEval n t d B).range := by
  have hm : monomial e a = a • monomial e (1 : ℂ) := by rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul, ← smul_monomial]
  exact Submodule.smul_mem _ a (leadingWordEval_monomial_one_mem_range α ha e he)

private theorem exponent_degree_le_weight_degree (e : PartIndex t 2 B →₀ ℕ) :
    e.degree ≤ (e.weight (fun m : PartIndex t 2 B => m.val)).degree := by
  rw [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum, map_sum]
  apply sum_le_sum
  intro m _
  rw [map_nsmul]
  change e m ≤ e m * m.val.degree
  exact Nat.le_mul_of_pos_right _ (by have := m.property.1; omega)

private theorem residual_degree_le (tail : Fin t → ℕ) (α : Fin t →₀ ℕ) :
    (stripExponent tail - α).degree ≤ ∑ i, tail i := by
  rw [Finsupp.degree_eq_sum]
  exact sum_le_sum (fun i _ => by rw [Finsupp.coe_tsub, Pi.sub_apply, stripExponent_apply]; exact Nat.sub_le _ _)

/-- Every leading-row chart is in the image of the linear evaluation on all profiles. -/
theorem splitLeadingRow_top_mem_wordRange (hn : 0 < n) (tail : Fin t → ℕ)
    (p : RowPolynomial ℂ (n + 1) t) (hp : p ∈ rowChartSpace (n + 1) d tail) :
    splitLeadingRow n t (rowDegreePart 0 d p) ∈ (leadingWordEval n t d (∑ i, tail i)).range := by
  let q := splitLeadingRow n t (rowDegreePart 0 d p)
  let B := ∑ i, tail i
  have hq : q.IsHomogeneous d := splitLeadingRow_top_isHomogeneous p d
  obtain ⟨f,hf,h⟩ := splitLeadingRow_top_has_multigraded_coeff_lift hn tail p hp
  change q ∈ (leadingWordEval n t d B).range
  change q = _ at h
  rw [h]
  apply Submodule.sum_mem
  intro α hα
  have hdegree : α.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hq (mem_support_iff.1 hα)
  conv in aeval (centeredPowerSum n t B) (f α) => rw [(f α).as_sum]
  simp only [map_sum]
  apply Submodule.sum_mem
  intro e he
  have hres := hf α (mem_support_iff.1 he)
  have he' := exponent_degree_le_weight_degree e
  rw [hres] at he'
  exact leadingWordEval_monomial_mem_range α hdegree e (he'.trans (residual_degree_le tail α)) _

end
end Foulkes.FixedScale.Parts
