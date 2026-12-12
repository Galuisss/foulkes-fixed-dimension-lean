import Foulkes.FixedScale.BinaryTailCoefficient
import Mathlib.Data.Fin.Tuple.Sort

open Foulkes.Finite MvPolynomial

namespace Foulkes.FixedScale

noncomputable def complexAlternant {r : ℕ} (l : Fin r → ℕ) : MvPolynomial (Fin r) ℂ :=
  MvPolynomial.map (Int.castRingHom ℂ) (stripAlternant l)

def StrictExponents (r D : ℕ) : Finset (Fin r → ℕ) :=
  (Finset.piAntidiag Finset.univ D).filter StrictAnti

theorem rename_complexAlternant {r : ℕ} (l : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    rename σ (complexAlternant l) =
      C ((Equiv.Perm.sign σ : ℤ) : ℂ) * complexAlternant l := by
  unfold complexAlternant
  rw [← MvPolynomial.map_rename, rename_stripAlternant, map_mul, MvPolynomial.map_C]
  rfl

private theorem coeff_complexAlternant_strict {r : ℕ} {u l : Fin r → ℕ}
    (hu : StrictAnti u) (hl : StrictAnti l) :
    (complexAlternant u).coeff (stripExponent l) = if u = l then 1 else 0 := by
  classical
  unfold complexAlternant
  rw [MvPolynomial.coeff_map, coeff_stripAlternant_strict u l hu hl]
  split_ifs <;> simp

private theorem alternating_coeff_perm {r : ℕ} {q : MvPolynomial (Fin r) ℂ}
    (hq : ∀ σ : Equiv.Perm (Fin r), rename σ q = C ((Equiv.Perm.sign σ : ℤ) : ℂ) * q)
    (l : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    q.coeff (stripExponent (l ∘ σ)) = (Equiv.Perm.sign σ : ℤ) * q.coeff (stripExponent l) := by
  have he : Finsupp.mapDomain σ (stripExponent (l ∘ σ)) = stripExponent l := by
    ext i
    simp [Finsupp.mapDomain_equiv_apply]
  have h := MvPolynomial.coeff_rename_mapDomain σ σ.injective q (stripExponent (l ∘ σ))
  rw [he, hq, MvPolynomial.coeff_C_mul] at h
  exact h.symm

private theorem alternating_coeff_repeat {r : ℕ} {q : MvPolynomial (Fin r) ℂ}
    (hq : ∀ σ : Equiv.Perm (Fin r), rename σ q = C ((Equiv.Perm.sign σ : ℤ) : ℂ) * q)
    {l : Fin r → ℕ} {i j : Fin r} (hij : i ≠ j) (hl : l i = l j) :
    q.coeff (stripExponent l) = 0 := by
  have he : l ∘ Equiv.swap i j = l := by
    funext k
    by_cases hi : k = i
    · subst k; simp [hl]
    by_cases hj : k = j
    · subst k; simp [hl]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  have h := alternating_coeff_perm hq l (Equiv.swap i j)
  rw [he, Equiv.Perm.sign_swap hij] at h
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h
  linear_combination h / 2

theorem alternating_eq_of_strict_coeffs {r : ℕ} {p q : MvPolynomial (Fin r) ℂ}
    (hp : ∀ σ : Equiv.Perm (Fin r), rename σ p = C ((Equiv.Perm.sign σ : ℤ) : ℂ) * p)
    (hq : ∀ σ : Equiv.Perm (Fin r), rename σ q = C ((Equiv.Perm.sign σ : ℤ) : ℂ) * q)
    (hcoeff : ∀ l : Fin r → ℕ, StrictAnti l → p.coeff (stripExponent l) = q.coeff (stripExponent l)) :
    p = q := by
  classical
  apply MvPolynomial.ext
  intro k
  let l : Fin r → ℕ := fun i ↦ k i
  have he : stripExponent l = k := by ext i; simp [l]
  rw [← he]
  by_cases hinj : Function.Injective l
  · let σ : Equiv.Perm (Fin r) := (Fin.revPerm : Equiv.Perm (Fin r)).trans (Tuple.sort l)
    have ha : StrictAnti (l ∘ σ) :=
      ((Tuple.monotone_sort l).comp_antitone Fin.rev_strictAnti.antitone).strictAnti_of_injective
        (hinj.comp σ.injective)
    have hc := hcoeff (l ∘ σ) ha
    rw [alternating_coeff_perm hp, alternating_coeff_perm hq] at hc
    have hs : (((Equiv.Perm.sign σ : ℤ) : ℂ)) ≠ 0 := by
      exact_mod_cast Units.ne_zero (Equiv.Perm.sign σ)
    exact mul_left_cancel₀ hs hc
  · obtain ⟨i,j,hl,hij⟩ : ∃ i j, l i = l j ∧ i ≠ j := by
      simpa [Function.Injective] using hinj
    rw [alternating_coeff_repeat hp hij hl, alternating_coeff_repeat hq hij hl]

/-- Every homogeneous alternating polynomial is a sum of its decreasing
alternants, with coefficients read from the decreasing exponent tuples. -/
theorem homogeneous_alternant_expansion {r D : ℕ} {p : MvPolynomial (Fin r) ℂ}
    (hhom : p.IsHomogeneous D)
    (hp : ∀ σ : Equiv.Perm (Fin r), rename σ p = C ((Equiv.Perm.sign σ : ℤ) : ℂ) * p) :
    p = ∑ l ∈ StrictExponents r D, C (p.coeff (stripExponent l)) * complexAlternant l := by
  classical
  let q := ∑ l ∈ StrictExponents r D, C (p.coeff (stripExponent l)) * complexAlternant l
  have hq (σ : Equiv.Perm (Fin r)) :
      rename σ q = C ((Equiv.Perm.sign σ : ℤ) : ℂ) * q := by
    unfold q
    simp only [map_sum, map_mul, rename_C, rename_complexAlternant, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hqhom : q.IsHomogeneous D := by
    unfold q
    apply IsHomogeneous.sum
    intro l hl
    have hd := (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hl).1).1
    have hAlt : (complexAlternant l).IsHomogeneous D := by
      unfold complexAlternant
      exact hd ▸ (stripAlternant_isHomogeneous l).map (Int.castRingHom ℂ)
    simpa only [zero_add] using (MvPolynomial.isHomogeneous_C _ _).mul hAlt
  refine alternating_eq_of_strict_coeffs hp hq fun l hl ↦ ?_
  by_cases hdeg : (∑ i, l i) = D
  · have hm : l ∈ StrictExponents r D := Finset.mem_filter.mpr ⟨by simp [hdeg], hl⟩
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    rw [Finset.sum_eq_single_of_mem l hm]
    · rw [coeff_complexAlternant_strict hl hl, ite_eq_left rfl, mul_one]
    · intro j hj hne
      rw [coeff_complexAlternant_strict (Finset.mem_filter.mp hj).2 hl, ite_eq_right hne, mul_zero]
  · have hdeg' : (stripExponent l).degree ≠ D := by
      simpa [Finsupp.degree_eq_sum] using hdeg
    rw [hhom.coeff_eq_zero hdeg', hqhom.coeff_eq_zero hdeg']

end Foulkes.FixedScale
