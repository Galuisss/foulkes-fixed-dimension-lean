import Foulkes.Finite.YoungCharacters
import Foulkes.Finite.YoungDegreeDet

namespace OAI.Problem346.FiniteCharacter
noncomputable section
open scoped BigOperators Classical
open Foulkes.Finite

/-- Content words are the monomial coefficients of a power of the coordinate sum. -/
theorem contentColourings_card_eq_coeff (I : Type) [Fintype I] (n : ℕ) (r : Fin n → ℕ) :
    (Nat.card (ContentColourings I (Fin n) r) : ℤ) =
      (((∑ i : Fin n, MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ Fintype.card I).coeff
        (stripExponent r)) := by
  have hp : (∑ i : Fin n, MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ^ Fintype.card I =
      ∑ c : I → Fin n, ∏ p, (MvPolynomial.X (c p) : MvPolynomial (Fin n) ℤ) := by
    calc
      _ = ∏ _p : I, (∑ i : Fin n, MvPolynomial.X i : MvPolynomial (Fin n) ℤ) := by simp
      _ = _ := Fintype.prod_sum (fun _p : I => fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ))
  rw [hp, MvPolynomial.coeff_sum]
  have hm (c : I → Fin n) : (∏ p, (MvPolynomial.X (c p) : MvPolynomial (Fin n) ℤ)) =
      MvPolynomial.monomial (stripExponent (colouringContent c)) 1 := by
    have he : (∑ p : I, Finsupp.single (c p) 1) = stripExponent (colouringContent c) := by
      ext i
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, stripExponent_apply,
        colouringContent, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    simp only [MvPolynomial.X]
    rw [← MvPolynomial.monomial_sum_one, he]
  simp_rw [hm]
  simp only [MvPolynomial.coeff_monomial, stripExponent_inj]
  let e : ContentColourings I (Fin n) r ≃
      {c : I → Fin n // ∀ i, colouringContent c i = r i} :=
    { toFun := fun c => ⟨fun p => c.val p, c.property⟩
      invFun := fun c => ⟨fun p => c.val p, c.property⟩
      left_inv := fun c => by apply Subtype.ext; rfl
      right_inv := fun c => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast
  simp only [funext_iff]

/-- The multinomial formula for the dimension of the genuine Young module. -/
theorem contentColourings_card_eq_multinomial (I : Type) [Fintype I] (n : ℕ)
    (r : Fin n → ℕ) (hr : (∑ h, r h) = Fintype.card I) :
    Nat.card (ContentColourings I (Fin n) r) = Nat.multinomial Finset.univ r := by
  have h := contentColourings_card_eq_coeff I n r
  rw [MvPolynomial.coeff_sum_X_pow_of_fintype] at h
  have hd : (stripExponent r).sum (fun _ m => m) = Fintype.card I := by
    rw [Finsupp.sum_fintype (stripExponent r) (fun _ m => m) (fun _ => rfl)]
    simpa only [stripExponent_apply] using hr
  rw [ite_eq_left hd] at h
  have he : (stripExponent r).multinomial = Nat.multinomial Finset.univ r := by
    have hf : ⇑(stripExponent r) = r := by funext i; simp
    exact (Finsupp.multinomial_of_support_subset
      (d := stripExponent r) (s := (Finset.univ : Finset (Fin n)))
        (Finset.subset_univ _)).symm.trans (congrArg (Nat.multinomial Finset.univ) hf)

  rw [he] at h
  exact_mod_cast h

/-- The genuine content-word dimension as a product of reciprocal factorials. -/
theorem contentColourings_card_real (I : Type) [Fintype I] (n : ℕ)
    (r : Fin n → ℕ) (hr : (∑ h, r h) = Fintype.card I) :
    (Nat.card (ContentColourings I (Fin n) r) : ℝ) =
      ((Fintype.card I).factorial : ℝ) * ∏ h, ((r h).factorial : ℝ)⁻¹ := by
  rw [contentColourings_card_eq_multinomial I n r hr]
  have h := Nat.multinomial_spec Finset.univ r
  rw [hr] at h
  have hR : (∏ h, ((r h).factorial : ℝ)) * (Nat.multinomial Finset.univ r : ℝ) =
      ((Fintype.card I).factorial : ℝ) := by exact_mod_cast h
  have hd : (∏ h, ((r h).factorial : ℝ)) ≠ 0 := by positivity
  calc
    _ = ((Fintype.card I).factorial : ℝ) / ∏ h, ((r h).factorial : ℝ) := by
      apply (eq_div_iff hd).2
      nlinarith [hR]
    _ = _ := by rw [div_eq_mul_inv, Finset.prod_inv_distrib]

theorem youngPermutationRep_one_real (I : Type) [Fintype I] (n : ℕ) (r : Fin n → ℕ) :
    ((youngPermutationRep I (Fin n) r).character 1).re =
      (Nat.card (ContentColourings I (Fin n) r) : ℝ) := by
  have he : (youngPermutationRep I (Fin n) r).character 1 =
      (Nat.card (ContentColourings I (Fin n) r) : ℂ) := by
    simp [youngPermutationRep, Nat.card_eq_fintype_card]
  rw [he]
  simp

theorem youngReciprocalFactorial_content {n : ℕ} (lam : Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (h : Fin n) :
    youngReciprocalFactorial (youngShifted lam h) (weightStaircase n (σ h)) =
      if 0 ≤ jacobiTrudiContent lam σ h then
        (((jacobiTrudiContent lam σ h).toNat).factorial : ℝ)⁻¹ else 0 := by
  have hn : 0 ≤ jacobiTrudiContent lam σ h ↔
      weightStaircase n (σ h) ≤ youngShifted lam h :=
    youngJacobiTrudiContent_nonneg lam σ h
  have ht : (jacobiTrudiContent lam σ h).toNat =
      youngShifted lam h - weightStaircase n (σ h) :=
    youngJacobiTrudiContent_toNat lam σ h
  simp only [youngReciprocalFactorial, ← hn, ← ht]

/-- The actual Jacobi--Trudi degree is a positive factorial times its classical determinant. -/
theorem jacobiTrudiYoungCharacter_degree_eq_det (I : Type) [Fintype I] (n : ℕ)
    (lam : Fin n → ℕ) (hdeg : (∑ h, lam h) = Fintype.card I) :
    (jacobiTrudiYoungCharacter I lam 1).re = ((Fintype.card I).factorial : ℝ) *
      (Matrix.of fun i j : Fin n =>
        youngReciprocalFactorial (youngShifted lam i) (weightStaircase n j)).det := by
  rw [jacobiTrudiYoungCharacter, Complex.re_sum,
    ← Matrix.det_transpose (Matrix.of fun i j : Fin n =>
      youngReciprocalFactorial (youngShifted lam i) (weightStaircase n j)),
    Matrix.det_apply', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  by_cases hp : ∀ h, 0 ≤ jacobiTrudiContent lam σ h
  · have hprod : (∏ h, youngReciprocalFactorial (youngShifted lam h) (weightStaircase n (σ h))) =
        ∏ h, (((jacobiTrudiContent lam σ h).toNat).factorial : ℝ)⁻¹ := by
      apply Finset.prod_congr rfl
      intro h hh
      rw [youngReciprocalFactorial_content, ite_eq_left (hp h)]
    rw [hprod]
    simp only [ite_eq_left hp, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      zero_mul, sub_zero, youngPermutationRep_one_real]
    rw [contentColourings_card_real I n _ ((jacobiTrudiContent_sum_toNat lam σ hp).trans hdeg)]
    ring
  · obtain ⟨h, hh⟩ := not_forall.mp hp
    have hprod : (∏ h, youngReciprocalFactorial (youngShifted lam h) (weightStaircase n (σ h))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ h)
      rw [youngReciprocalFactorial_content, ite_eq_right hh]
    simp [hp, hprod]

/-- Genuine Jacobi--Trudi characters have strictly positive degree. -/
theorem jacobiTrudiYoungCharacter_degree_pos (I : Type) [Fintype I] (n : ℕ)
    (lam : Fin n → ℕ) (hlam : Antitone lam) (hdeg : (∑ h, lam h) = Fintype.card I) :
    0 < (jacobiTrudiYoungCharacter I lam 1).re := by
  rw [jacobiTrudiYoungCharacter_degree_eq_det I n lam hdeg]
  apply mul_pos (by positivity)
  exact youngReciprocalFactorial_det_pos n (youngShifted lam) (youngShifted_strictAnti lam hlam)

/-- The signed Young construction is an actual irreducible trace character. -/
theorem jacobiTrudiYoungCharacter_is_irreducible (I : Type) [Fintype I] (n : ℕ)
    (lam : Fin n → ℕ) (hlam : Antitone lam) (hdeg : (∑ h, lam h) = Fintype.card I) :
    ∃ T : ComplexIrrep (Equiv.Perm I), jacobiTrudiYoungCharacter I lam = T.rep.character :=
  jacobiTrudiYoungCharacter_irreducible I lam
    (jacobiTrudiYoungCharacter_norm_one I n lam hlam hdeg)
    (jacobiTrudiYoungCharacter_degree_pos I n lam hlam hdeg)


end
end OAI.Problem346.FiniteCharacter
