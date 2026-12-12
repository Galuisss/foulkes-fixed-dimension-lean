import Foulkes.Parts.Pieri
import Mathlib.Data.Fin.Tuple.Sort

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

noncomputable section

variable {t : ℕ}

/-- Coefficientwise form of alternation under permutations of the variables. -/
def AlternatingCoefficients (p : P t) : Prop :=
  ∀ (u : Fin t → ℕ) (σ : Equiv.Perm (Fin t)),
    p.coeff (stripExponent (fun i => u (σ i))) =
      (σ.sign : ℤ) * p.coeff (stripExponent u)

theorem alternatingCoefficients_mul_alternant {p : P t} (hp : p.IsSymmetric)
    (u : Fin t → ℕ) : AlternatingCoefficients (p * stripAlternant u) :=
  coeff_symmetric_mul_alternant_perm hp u

def youngUnshifted (u : Fin t → ℕ) (i : Fin t) : ℕ := u i - weightStaircase t i

theorem youngUnshifted_antitone (u : Fin t → ℕ) (hu : StrictAnti u) :
    Antitone (youngUnshifted u) := by
  cases t with
  | zero => exact fun i => Fin.elim0 i
  | succ t =>
    rw [Fin.antitone_iff_succ_le]
    intro i
    have h := hu (Fin.castSucc_lt_succ (i := i))
    simp only [youngUnshifted, weightStaircase, Fin.val_succ, Fin.val_castSucc]
    have hi := i.isLt
    omega

theorem youngShifted_unshifted (u : Fin t → ℕ) (hu : StrictAnti u) :
    youngShifted (youngUnshifted u) = u := by
  cases t with
  | zero => funext i; exact Fin.elim0 i
  | succ t =>
    have hv : Antitone (fun i : Fin (t + 1) => u i + i.val) := by
      rw [Fin.antitone_iff_succ_le]
      intro i
      have h := hu (Fin.castSucc_lt_succ (i := i))
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    funext i
    have h := hv (Fin.le_last i)
    simp only [Fin.val_last] at h
    simp only [youngShifted, youngUnshifted, weightStaircase]
    omega

private theorem AlternatingCoefficients.repeat {p : P t} (hp : AlternatingCoefficients p)
    (v : Fin t → ℕ) {i j : Fin t} (hij : i ≠ j) (he : v i = v j) :
    p.coeff (stripExponent v) = 0 := by
  have h : (fun k => v (Equiv.swap i j k)) = v := by
    funext k
    by_cases hi : k = i
    · subst k; simp [he]
    by_cases hj : k = j
    · subst k; simp [he]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have ha := hp v (Equiv.swap i j)
  rw [h, Equiv.Perm.sign_swap hij] at ha
  simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at ha
  omega

/-- Alternating polynomials are determined by their strictly decreasing coefficients. -/
theorem AlternatingCoefficients.ext {p q : P t} (hp : AlternatingCoefficients p)
    (hq : AlternatingCoefficients q)
    (he : ∀ u : Fin t → ℕ, StrictAnti u → p.coeff (stripExponent u) = q.coeff (stripExponent u)) :
    p = q := by
  ext m
  let u : Fin t → ℕ := fun i => m i
  have hm : stripExponent u = m := by ext i; simp [u]
  rw [← hm]
  by_cases hinj : Function.Injective u
  · let σ := Tuple.sort (α := ℕᵒᵈ) u
    have hsort : StrictAnti (fun i => u (σ i)) := by
      have hmono : Antitone (fun i => u (σ i)) := Tuple.monotone_sort (α := ℕᵒᵈ) u
      intro i j hij
      exact lt_of_le_of_ne (hmono hij.le) (fun hh =>
        hij.ne (σ.injective (hinj hh.symm)))
    have hh := he _ hsort
    rw [hp, hq] at hh
    exact mul_left_cancel₀ (Units.ne_zero σ.sign) hh
  · have h : ∃ i j, u i = u j ∧ i ≠ j := by
      by_contra! h
      exact hinj (fun _ _ heq => h _ _ heq)
    obtain ⟨i,j,heq,hij⟩ := h
    rw [hp.repeat u hij heq, hq.repeat u hij heq]

theorem coeff_stripAlternant_of_strictAnti (u v : Fin t → ℕ) (hu : StrictAnti u)
    (hv : StrictAnti v) :
    (stripAlternant u).coeff (stripExponent v) = if u = v then 1 else 0 := by
  unfold stripAlternant
  rw [coeff_sum, sum_eq_single (1 : Equiv.Perm (Fin t))]
  · simp [coeff_monomial]
  · intro σ _ hσ
    rw [coeff_monomial]
    apply ite_eq_right
    intro he
    have h := stripExponent_inj.mp he
    apply hσ
    have hmono : StrictMono σ := by
      intro i j hij
      apply hu.lt_iff_gt.mp
      change (fun x => u (σ x)) j < (fun x => u (σ x)) i
      rw [h]
      exact hv hij
    exact Equiv.ext (fun i => congrFun hmono.eq_id i)
  · simp

/-- Expansion of an alternating polynomial over the strictly decreasing support. -/
theorem AlternatingCoefficients.expansion {p : P t} (hp : AlternatingCoefficients p) :
    p = ∑ e ∈ p.support.filter (fun e => StrictAnti (fun i => e i)),
      C (p.coeff e) * stripAlternant (fun i => e i) := by
  let s := p.support.filter (fun e => StrictAnti (fun i => e i))
  let q (e : Fin t →₀ ℕ) := C (p.coeff e) * stripAlternant (fun i => e i)
  change p = ∑ e ∈ s, q e
  have hq : AlternatingCoefficients (∑ e ∈ s, q e) := by
    intro u σ
    simp only [coeff_sum, mul_sum]
    apply sum_congr rfl
    intro e _
    exact alternatingCoefficients_mul_alternant (fun σ => rename_C σ _) _ _ _
  apply hp.ext hq
  intro u hu
  rw [coeff_sum, sum_eq_single (stripExponent u)]
  · change p.coeff (stripExponent u) = (C (p.coeff (stripExponent u)) * stripAlternant u).coeff _
    simp only [coeff_C_mul, coeff_stripAlternant_of_strictAnti u u hu hu, ite_true, mul_one]
  · intro e he hne
    have heq : (fun i => e i) ≠ u := by
      intro h
      apply hne
      ext i
      simpa only [stripExponent_apply] using congrFun h i
    rw [show (q e).coeff (stripExponent u) = p.coeff e *
      (stripAlternant (fun i => e i)).coeff (stripExponent u) from coeff_C_mul _ _ _,
      coeff_stripAlternant_of_strictAnti _ _ (mem_filter.1 he).2 hu, ite_eq_right heq, mul_zero]
  · intro h
    have hz : p.coeff (stripExponent u) = 0 :=
      by_contra fun hne => h (mem_filter.2 ⟨mem_support_iff.2 hne, by simpa only [stripExponent_apply]⟩)
    simp [q, hz]

end
end Foulkes.FixedScale.Parts
