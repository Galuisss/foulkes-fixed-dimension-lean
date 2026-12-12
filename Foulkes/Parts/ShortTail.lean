import Foulkes.Parts.Regrade
import Foulkes.Parts.Precision
import Foulkes.FixedScale.Shift

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite Foulkes.TailStability

noncomputable section

variable {t a n : ℕ}

def tailAlternant (t : ℕ) : P (t + 1) := rename Fin.succ (stripAlternant (weightStaircase t))

def tailEuler (t : ℕ) : P (t + 1) := ∏ i : Fin t, (1 - X i.succ)

def radialEuler (t : ℕ) : P (t + 1) := ∏ i : Fin (t + 1), (1 - radialRegrade t (X i))

def shiftedReadExponent (n : ℕ) (μ : Fin (t + 1) → ℕ) : Fin (t + 1) →₀ ℕ :=
  stripExponent (Fin.cons ((∑ i, μ i) - n) (youngShifted (fun i : Fin t => μ i.succ)))

theorem radialExponent_youngShifted (μ : Fin (t + 1) → ℕ) (hn : n ≤ ∑ i, μ i) :
    radialExponent t (stripExponent (youngShifted μ)) = shiftedReadExponent n μ +
      Finsupp.single 0 (n + ∑ i : Fin (t + 1), weightStaircase (t + 1) i) := by
  ext i
  cases i using Fin.cases with
  | zero =>
    simp only [radialExponent_zero, Finsupp.degree_eq_sum, stripExponent_apply, youngShifted,
      Finsupp.add_apply, shiftedReadExponent, Fin.cons_zero, Finsupp.single_eq_same, sum_add_distrib]
    omega
  | succ i =>
    simp only [radialExponent_succ, stripExponent_apply, youngShifted, Finsupp.add_apply,
      shiftedReadExponent, Fin.cons_succ, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i), add_zero]
    simp only [weightStaircase, Fin.val_succ]
    omega

theorem radialRegrade_staircase (t : ℕ) :
    radialRegrade t (stripAlternant (weightStaircase (t + 1))) =
      X 0 ^ (∑ i : Fin (t + 1), weightStaircase (t + 1) i) * (tailEuler t * tailAlternant t) := by
  rw [radialRegrade_homogeneous (stripAlternant_isHomogeneous _), firstOne_staircase, map_mul]
  simp only [tailEuler, tailAlternant, map_prod, map_sub, map_one, rename_X]

/-- The exact target coefficient after subtracting one radial degree per selected part. -/
theorem coeff_nonemptyParts_regraded (μ : Fin (t + 1) → ℕ) (hn : n ≤ ∑ i, μ i) :
    (((∏ i : Fin (t + 1), (1 - X i)) * PowerSeries.coeff n (nonemptyParts (t + 1) a) *
      stripAlternant (weightStaircase (t + 1))).coeff (stripExponent (youngShifted μ))) =
      (radialEuler t * tailEuler t * completeWeight (shiftedLetter (t := t) (a := a)) n *
        tailAlternant t).coeff (shiftedReadExponent n μ) := by
  rw [← coeff_radialRegrade, map_mul, map_mul, radialRegrade_nonemptyParts, radialRegrade_staircase,
    radialExponent_youngShifted μ hn]
  simp only [map_prod, map_sub, map_one]
  let D := ∑ i : Fin (t + 1), weightStaircase (t + 1) i
  let U := completeWeight (shiftedLetter (t := t) (a := a)) n
  change (radialEuler t * (X 0 ^ n * U) * (X 0 ^ D * (tailEuler t * tailAlternant t))).coeff
      (shiftedReadExponent n μ + Finsupp.single 0 (n + D)) = _
  rw [show radialEuler t * (X 0 ^ n * U) * (X 0 ^ D * (tailEuler t * tailAlternant t)) =
    (radialEuler t * tailEuler t * U * tailAlternant t) * X 0 ^ (n + D) by rw [pow_add]; ring]
  change (_ * ((monomial (Finsupp.single 0 1) 1 : P (t + 1)) ^ (n + D))).coeff _ = _
  simp [monomial_pow, Finsupp.smul_single, coeff_mul_monomial]
  rfl

def pureFirstPart (t : ℕ) {a : ℕ} (ha : 0 < a) : NonemptyAlphabet t a :=
  ⟨⟨0,ha⟩, ⟨fun i => if i = 0 then 1 else 0, by simp⟩⟩

@[simp] theorem shiftedLetter_pureFirstPart (t : ℕ) {a : ℕ} (ha : 0 < a) :
    shiftedLetter (pureFirstPart t ha) = 1 := by
  unfold shiftedLetter
  have he : stripExponent (Fin.cons (0 : ℕ) (fun i : Fin t => if i.succ = 0 then 1 else 0)) = 0 := by
    ext j
    cases j using Fin.cases <;> simp
  change monomial (stripExponent (Fin.cons (0 : ℕ) (fun i : Fin t => if i.succ = 0 then 1 else 0))) 1 = 1
  rw [he, monomial_zero', C_1]

abbrev NonconstantParts (t : ℕ) {a : ℕ} (ha : 0 < a) :=
  {β : NonemptyAlphabet t a // β ≠ pureFirstPart t ha}

theorem nonconstant_minGrade (β : NonconstantParts t (a := a) ha) :
    MinGrade Finsupp.degree 1 (shiftedLetter β.val) := by
  rcases β with ⟨⟨k,e⟩,hne⟩
  unfold shiftedLetter
  apply (MinGrade.monomial _ _ _).of_le
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  simp only [stripExponent_apply, Fin.cons_zero, Fin.cons_succ]
  by_contra! hh
  have hk : k.val = 0 := by omega
  have htail : (∑ i : Fin t, e.val i.succ) = 0 := by omega
  have hrow (i : Fin t) : e.val i.succ = 0 :=
    Nat.eq_zero_of_le_zero ((single_le_sum (fun i _ => Nat.zero_le (e.val i.succ))
      (mem_univ i)).trans_eq htail)
  have hsize : e.val 0 = 1 := by
    have he := (mem_piAntidiag.1 e.property).1
    rw [Fin.sum_univ_succ, htail, add_zero] at he
    omega
  apply hne
  have he : k = (⟨0, ha⟩ : Fin a) := Fin.ext hk
  subst k
  congr 1
  apply Subtype.ext
  funext i
  cases i using Fin.cases with
  | zero => simpa only [pureFirstPart, ite_true] using hsize
  | succ i => simpa [pureFirstPart] using hrow i

/-- Replacing the count restriction by independent finite geometric factors
is exact at a short-tail coefficient. -/
theorem coeff_nonemptyParts_drop_count (μ : Fin (t + 1) → ℕ) (ha : 0 < a)
    (hn : n ≤ ∑ i, μ i)
    (hshort : ((∑ i, μ i) - n) + (∑ i : Fin t, μ i.succ) ≤ n) :
    (((∏ i : Fin (t + 1), (1 - X i)) * PowerSeries.coeff n (nonemptyParts (t + 1) a) *
      stripAlternant (weightStaircase (t + 1))).coeff (stripExponent (youngShifted μ))) =
      (radialEuler t * tailEuler t * (∏ β : NonconstantParts t ha, geomPrefix n (shiftedLetter β.val)) *
        tailAlternant t).coeff (shiftedReadExponent n μ) := by
  rw [coeff_nonemptyParts_regraded μ hn,
    completeWeight_of_distinguished_one _ (pureFirstPart t ha) (shiftedLetter_pureFirstPart t ha)]
  let u := fun β : NonconstantParts t ha => shiftedLetter β.val
  have hc := completePrefix_agree_geomProduct u Finsupp.degree n nonconstant_minGrade
  let D := ∑ i : Fin t, weightStaircase t i
  have hΔ : MinGrade Finsupp.degree D (tailAlternant t) := by
    intro e he
    exact ((IsHomogeneous.rename_isHomogeneous_iff (Fin.succ_injective t)).2
      (stripAlternant_isHomogeneous (weightStaircase t))).coeff_eq_zero he.ne
  have hp := ((show AgreeThrough Finsupp.degree n (radialEuler t * tailEuler t)
      (radialEuler t * tailEuler t) from fun _ _ => rfl).mul hc).mul_with_minGrade hΔ
  apply hp
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  simp only [shiftedReadExponent, stripExponent_apply, Fin.cons_zero, Fin.cons_succ,
    youngShifted, sum_add_distrib]
  omega

end
end Foulkes.FixedScale.Parts
