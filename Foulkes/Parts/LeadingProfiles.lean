import Foulkes.Parts.ProfileWords
import Foulkes.Parts.BranchBound

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite OAI.Problem346.FiniteCharacter

noncomputable section

variable {t : ℕ}

abbrev LeadingProfile (B : ℕ) := Fin (B - 1) → Fin (B + 1)

abbrev LeadingProfileTag (B : ℕ) := Option (Fin (B - 1))

def leadingProfileCounts {B : ℕ} (c : LeadingProfile B) : LeadingProfileTag B → ℕ :=
  Option.rec 1 (fun j => (c j).val)

def leadingProfileWidths (d B : ℕ) : LeadingProfileTag B → ℕ :=
  Option.rec d (fun j => j.val + 2)

theorem orbitPolynomial_leadingProfile (t d B : ℕ) (c : LeadingProfile B) :
    orbitPolynomial (profilePositionGroup (leadingProfileCounts c) (leadingProfileWidths d B)) t =
      hAdams t 1 d * ∏ j : Fin (B - 1), plethysmWeight t (j.val + 2) (c j).val := by
  rw [orbitPolynomial_profilePositionGroup, Fintype.prod_option]
  simp [leadingProfileWidths, leadingProfileCounts, plethysmWeight_one_outer]

private theorem shellPrefix_eq (t B v : ℕ) :
    (∑ k : Fin (B + 1), plethysmWeight t v k.val) = completePrefix B (innerWeight t v) := by
  rw [Fin.sum_univ_eq_sum_range]
  rfl

private theorem innerWeight_minGrade (t v : ℕ) (hv : 1 ≤ v) (m : InnerWeights t v) :
    MinGrade Finsupp.degree 1 (innerWeight t v m) := by
  apply (MinGrade.monomial _ _ _).of_le
  simp only [Finsupp.degree_eq_sum, stripExponent_apply, (mem_piAntidiag.1 m.property).1, hv]

private theorem E_agree_profilePolynomial (t B : ℕ) :
    AgreeThrough Finsupp.degree B (E t B)
      (∏ j : Fin (B - 1), ∑ k : Fin (B + 1), plethysmWeight t (j.val + 2) k.val) := by
  refine (E_agree_ordinaryPartProduct t B).trans ?_
  have he : ordinaryPartProduct t B B =
      ∏ j : Fin (B - 1), ∏ m : InnerWeights t (j.val + 2), geomPrefix B (innerWeight t (j.val + 2) m) := by
    unfold ordinaryPartProduct
    rw [← Equiv.prod_comp (nonsingletonIndex (t := t) (B := B)) (fun m => geomPrefix B (monomial m.val 1)),
      Fintype.prod_sigma]
    rfl
  rw [he]
  refine AgreeThrough.prod _ _ _ (fun j _ => ?_)
  rw [shellPrefix_eq]
  exact (completePrefix_agree_geomProduct _ _ _ (innerWeight_minGrade _ _ (by omega))).symm

/-- The finite group profiles give the correct common first-shell coefficient. -/
theorem coeff_hAdams_mul_E_eq_sum_profiles (t d B : ℕ) (μ : Fin t → ℕ) (hμ : ∑ i, μ i ≤ B + d) :
    (hAdams t 1 d * E t B * stripAlternant (weightStaircase t)).coeff (stripExponent (youngShifted μ)) =
      ∑ c : LeadingProfile B,
        (orbitPolynomial (profilePositionGroup (leadingProfileCounts c) (leadingProfileWidths d B)) t *
          stripAlternant (weightStaircase t)).coeff (stripExponent (youngShifted μ)) := by
  let Δ := stripAlternant (weightStaircase t)
  let J := ∑ j : Fin t, weightStaircase t j
  let w := stripExponent (youngShifted μ)
  let A := hAdams t 1 d
  let L := ∏ j : Fin (B - 1), ∑ k : Fin (B + 1), plethysmWeight t (j.val + 2) k.val
  have hdeg : (A * Δ).IsHomogeneous (d + J) := by
    have hh : A.IsHomogeneous d := by
      unfold A
      rw [← plethysmWeight_one_outer]
      simpa only [mul_one] using plethysmWeight_isHomogeneous t d 1
    exact hh.mul (stripAlternant_isHomogeneous _)
  have hw : w.degree ≤ B + (d + J) := by
    simp only [w, Finsupp.degree_eq_sum, stripExponent_apply, youngShifted, sum_add_distrib]
    change (∑ i, μ i) + J ≤ _
    omega
  have he : (E t B * (A * Δ)).coeff w = (L * (A * Δ)).coeff w :=
    ((E_agree_profilePolynomial t B).mul_with_minGrade (minGrade_homogeneous hdeg)) hw
  change (A * E t B * Δ).coeff w = _
  rw [mul_comm A, mul_assoc, he, ← mul_assoc, mul_comm L A]
  unfold L
  rw [Fintype.prod_sum, mul_sum, sum_mul, coeff_sum]
  exact sum_congr rfl (fun c _ => by rw [orbitPolynomial_leadingProfile])

end
end Foulkes.FixedScale.Parts
