import Foulkes.Parts.AlternatingExpansion
import Foulkes.Parts.RepresentationProduct

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite OAI.Problem346.FiniteCharacter Representation

noncomputable section

variable {t : ℕ}

def shapeIrrep (l : Fin t → ℕ) (hl : Antitone l) : ComplexIrrep (Equiv.Perm (Fin (∑ i, l i))) :=
  (jacobiTrudiYoungCharacter_is_irreducible (Fin (∑ i, l i)) t l hl (by simp)).choose

theorem shapeIrrep_character (l : Fin t → ℕ) (hl : Antitone l) :
    jacobiTrudiYoungCharacter (Fin (∑ i, l i)) l = (shapeIrrep l hl).rep.character :=
  (jacobiTrudiYoungCharacter_is_irreducible (Fin (∑ i, l i)) t l hl (by simp)).choose_spec

def shapeWeight (l : Fin t → ℕ) (hl : Antitone l) : P t :=
  representationWeight (MonoidHom.id _) (shapeIrrep l hl).rep t

theorem shapeWeight_isSymmetric (l : Fin t → ℕ) (hl : Antitone l) : (shapeWeight l hl).IsSymmetric :=
  representationWeight_isSymmetric _ _ _

private theorem shapeWeight_coeff_of_character (I : Type) [Fintype I]
    (l m : Fin t → ℕ) (hl : Antitone l) (hm : Antitone m) (hs : (∑ i, l i) = Fintype.card I)
    (T : ComplexIrrep (Equiv.Perm I)) (hT : jacobiTrudiYoungCharacter I l = T.rep.character) :
    (representationWeight (MonoidHom.id _) T.rep t * stripAlternant (weightStaircase t)).coeff
      (stripExponent (youngShifted m)) =
      if l = m then 1 else 0 := by
  by_cases h : (∑ i, m i) = Fintype.card I
  · let F := (representationWeight (MonoidHom.id _) T.rep t * stripAlternant (weightStaircase t)).coeff
      (stripExponent (youngShifted m))
    have he : (F : ℂ) = characterPairing T.rep.character (jacobiTrudiYoungCharacter I m) :=
      representationWeight_pairing (MonoidHom.id _) T.rep m
    rw [← hT, jacobiTrudiYoungCharacter_orthogonality I t l m hl hm hs h] at he
    change F = _
    split_ifs at he ⊢ <;> exact_mod_cast he
  · rw [ite_eq_right (fun (e : l = m) => h (e ▸ hs))]
    apply ((representationWeight_homogeneous _ _).mul (stripAlternant_isHomogeneous _)).coeff_eq_zero
    simp only [Finsupp.degree_eq_sum, stripExponent_apply, youngShifted, sum_add_distrib]
    exact fun e => h (Nat.add_right_cancel e)

theorem shapeWeight_coeff (l m : Fin t → ℕ) (hl : Antitone l) (hm : Antitone m) :
    (shapeWeight l hl * stripAlternant (weightStaircase t)).coeff (stripExponent (youngShifted m)) =
      if l = m then 1 else 0 :=
  shapeWeight_coeff_of_character (Fin (∑ i, l i)) l m hl hm (by simp)
    (shapeIrrep l hl) (shapeIrrep_character l hl)

theorem SchurPositive.C_mul {p : P t} {c : ℤ} (hp : SchurPositive p) (hc : 0 ≤ c) :
    SchurPositive (C c * p) := by
  intro m hm
  rw [mul_assoc, coeff_C_mul]
  exact mul_nonneg hc (hp m hm)

theorem shapeWeight_mul_positive (l m : Fin t → ℕ) (hl : Antitone l) (hm : Antitone m) :
    SchurPositive (shapeWeight l hl * shapeWeight m hm) := by
  unfold shapeWeight
  rw [← representationWeight_mul]
  exact representationWeight_schurPositive _ _

/-- The finite list of decreasing exponents in the Weyl alternant of a polynomial. -/
def shapeSupport (p : P t) : Finset (Fin t →₀ ℕ) :=
  (p * stripAlternant (weightStaircase t)).support.filter (fun e => StrictAnti (fun i => e i))

theorem shapeSupport_antitone (p : P t) (e : shapeSupport p) :
    Antitone (youngUnshifted (fun i => e.val i)) :=
  youngUnshifted_antitone _ (mem_filter.1 e.property).2

/-- The coefficients in the expansion on normalized shape characters are the Weyl coefficients. -/
theorem symmetric_eq_sum_shapeWeights (p : P t) (hp : p.IsSymmetric) :
    p = ∑ e : shapeSupport p, C ((p * stripAlternant (weightStaircase t)).coeff e.val) *
      shapeWeight (youngUnshifted (fun i => e.val i)) (shapeSupport_antitone p e) := by
  let Δ := stripAlternant (weightStaircase t)
  let a (e : shapeSupport p) := (p * Δ).coeff e.val
  let w (e : shapeSupport p) := shapeWeight (youngUnshifted (fun i => e.val i))
    (shapeSupport_antitone p e)
  let q := ∑ e : shapeSupport p, C (a e) * w e
  change p = q
  have hΔ : Δ ≠ 0 := by
    have hd := coeff_stripAlternant_of_strictAnti (weightStaircase t) (weightStaircase t)
      (weightStaircase_strictAnti t) (weightStaircase_strictAnti t)
    change Δ.coeff _ = _ at hd
    intro he
    simp [he] at hd
  have hq : q.IsSymmetric := by
    intro σ
    unfold q w
    simp only [map_sum, map_mul, rename_C]
    exact sum_congr rfl fun e _ => congrArg (C (a e) * ·) (shapeWeight_isSymmetric _ _ σ)
  apply mul_right_cancel₀ hΔ
  apply (alternatingCoefficients_mul_alternant hp _).ext (alternatingCoefficients_mul_alternant hq _)
  intro u hu
  let m := youngUnshifted u
  have hm : Antitone m := youngUnshifted_antitone u hu
  have hm' : youngShifted m = u := youngShifted_unshifted u hu
  have hterm (e : shapeSupport p) : (C (a e) * w e * Δ).coeff (stripExponent u) =
      if e.val = stripExponent u then a e else 0 := by
    have hs := youngShifted_unshifted (fun i => e.val i) (mem_filter.1 e.property).2
    have he : youngUnshifted (fun i => e.val i) = m ↔ e.val = stripExponent u := by
      constructor
      · intro h
        ext i
        rw [stripExponent_apply]
        exact congrFun (hs.symm.trans ((congrArg youngShifted h).trans hm')) i
      · intro h
        simp only [h, stripExponent_apply, m]
    rw [mul_assoc, coeff_C_mul, ← hm', show (w e * Δ).coeff (stripExponent (youngShifted m)) =
      _ from shapeWeight_coeff _ _ _ hm, hm']
    by_cases h : e.val = stripExponent u
    · rw [ite_eq_left (he.2 h), ite_eq_left h, mul_one]
    · rw [ite_eq_right (fun h' => h (he.1 h')), ite_eq_right h, mul_zero]
  change (p * Δ).coeff (stripExponent u) = (q * Δ).coeff (stripExponent u)
  rw [show q = ∑ e : shapeSupport p, C (a e) * w e from rfl, sum_mul, coeff_sum]
  simp only [hterm]
  by_cases hmem : stripExponent u ∈ shapeSupport p
  · rw [sum_eq_single (⟨stripExponent u, hmem⟩ : shapeSupport p)]
    · simp [a]
    · intro e _ he
      exact ite_eq_right (fun hh => he (Subtype.ext hh))
    · simp
  · have hz : (p * Δ).coeff (stripExponent u) = 0 := by
      by_contra hh
      exact hmem (mem_filter.2 ⟨mem_support_iff.2 hh, by simpa only [stripExponent_apply]⟩)
    rw [hz]
    symm
    apply sum_eq_zero
    intro e _
    exact ite_eq_right (fun (he : e.val = stripExponent u) => hmem (he ▸ e.property))

/-- The product of symmetric polynomials with nonnegative Schur coefficients
has nonnegative Schur coefficients. -/
theorem SchurPositive.mul {p q : P t} (hp : SchurPositive p) (hq : SchurPositive q)
    (hps : p.IsSymmetric) (hqs : q.IsSymmetric) : SchurPositive (p * q) := by
  let Δ := stripAlternant (weightStaircase t)
  rw [symmetric_eq_sum_shapeWeights p hps, symmetric_eq_sum_shapeWeights q hqs, sum_mul]
  simp only [mul_sum]
  apply SchurPositive.sum
  intro e _
  apply SchurPositive.sum
  intro f _
  let u := youngUnshifted (fun i => e.val i)
  let v := youngUnshifted (fun i => f.val i)
  have hu := shapeSupport_antitone p e
  have hv := shapeSupport_antitone q f
  have hu' : stripExponent (youngShifted u) = e.val := by
    rw [youngShifted_unshifted _ (mem_filter.1 e.property).2]
    ext i
    simp
  have hv' : stripExponent (youngShifted v) = f.val := by
    rw [youngShifted_unshifted _ (mem_filter.1 f.property).2]
    ext i
    simp
  have he := hp u hu
  have hf := hq v hv
  rw [hu'] at he
  rw [hv'] at hf
  change SchurPositive ((C ((p * Δ).coeff e.val) * shapeWeight u hu) *
    (C ((q * Δ).coeff f.val) * shapeWeight v hv))
  rw [mul_mul_mul_comm, ← map_mul]
  exact (shapeWeight_mul_positive u v hu hv).C_mul (mul_nonneg he hf)

end
end Foulkes.FixedScale.Parts
