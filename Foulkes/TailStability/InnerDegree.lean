import Foulkes.TailStability.StrideCutoff

namespace Foulkes.TailStability

open scoped BigOperators
open Finset MvPolynomial Foulkes.Finite OAI.Problem346.FiniteCharacter

noncomputable section

private theorem coeff_mul_congr_below {r B : ℕ} {P Q : MvPolynomial (Fin r) ℤ}
    (hPQ : ∀ w : Fin r → ℕ, (∀ j, w j < B) → P.coeff (stripExponent w) = Q.coeff (stripExponent w))
    (A : MvPolynomial (Fin r) ℤ) (w : Fin r → ℕ) (hw : ∀ j, w j < B) :
    (A * P).coeff (stripExponent w) = (A * Q).coeff (stripExponent w) := by
  classical
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro v hv
  have hsum := mem_antidiagonal.1 hv
  have hle (j : Fin r) : v.2 j ≤ w j := by
    have h := congrArg (fun a : Fin r →₀ ℕ => a j) hsum
    simp only [Finsupp.add_apply, stripExponent_apply] at h
    omega
  have he : stripExponent (fun j => v.2 j) = v.2 := by ext j; simp
  rw [← he, hPQ _ (fun j => (hle j).trans_lt (hw j))]

private def firstRowPower (r d i : ℕ) : MvPolynomial (Fin r) ℤ :=
  powerWeight (fun z : FirstRowAlphabet r d => innerWeight r z.1 z.2) i

private theorem firstRowPower_eq_sum (r d i : ℕ) :
    firstRowPower r d i = ∑ k : Fin (d + 1), hAdams r i k.val := by
  classical
  unfold firstRowPower powerWeight
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro k _
  conv_rhs => rw [hAdams, ← Finset.sum_coe_sort]
  apply sum_congr rfl
  intro α _
  simp only [innerWeight, monomial_pow, one_pow]
  congr 2
  ext j
  simp

private theorem firstRowPower_succ (r d i : ℕ) :
    firstRowPower r (d + 1) i = firstRowPower r d i + hAdams r i (d + 1) := by
  rw [firstRowPower_eq_sum, firstRowPower_eq_sum, Fin.sum_univ_castSucc]
  rfl

private theorem firstRowPlethysm_newton (r d n : ℕ) :
    ((n : MvPolynomial (Fin r) ℤ) + 1) * firstRowPlethysm r d (n + 1) =
      ∑ i ∈ range (n + 1), firstRowPower r d (i + 1) * firstRowPlethysm r d (n - i) :=
  completeWeight_newton _ _

private theorem firstRowPlethysm_stable_succ (r d n : ℕ) :
    ∀ w : Fin r → ℕ, (∀ j, w j < d + 1 + (r - 1)) →
      (firstRowPlethysm r d n * stripAlternant (weightStaircase r)).coeff (stripExponent w) =
        (firstRowPlethysm r (d + 1) n * stripAlternant (weightStaircase r)).coeff (stripExponent w) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hw
    cases n with
    | zero => simp [firstRowPlethysm]
    | succ n =>
      let Δ := stripAlternant (weightStaircase r)
      change (firstRowPlethysm r d (n + 1) * Δ).coeff (stripExponent w) =
        (firstRowPlethysm r (d + 1) (n + 1) * Δ).coeff (stripExponent w)
      have hm : (n : ℤ) + 1 ≠ 0 := by omega
      apply mul_left_cancel₀ hm
      simp only [← coeff_C_mul, ← mul_assoc, map_add, map_natCast, map_one,
        firstRowPlethysm_newton, sum_mul, coeff_sum]
      apply sum_congr rfl
      intro t ht
      have hsmall : n - t < n + 1 := by omega
      calc
        _ = (firstRowPower r d (t + 1) * (firstRowPlethysm r (d + 1) (n - t) * Δ)).coeff
            (stripExponent w) := by
          rw [mul_assoc]
          exact coeff_mul_congr_below (ih _ hsmall) _ w hw
        _ = _ := by
          rw [firstRowPower_succ, add_mul, add_mul]
          simp only [AddMonoidAlgebra.coeff_add, mul_assoc]
          have hz (v : Fin r → ℕ) (hv : ∀ j, v j < d + 1 + (r - 1)) :
              (hAdams r (t + 1) (d + 1) * Δ).coeff (stripExponent v) =
                (0 : MvPolynomial (Fin r) ℤ).coeff (stripExponent v) := by
            simpa using coeff_hAdams_mul_staircase_eq_zero (Nat.succ_pos _) (Nat.succ_pos _) v hv
          have hzero := coeff_mul_congr_below hz (firstRowPlethysm r (d + 1) (n - t)) w hw
          simp only [mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hzero
          rw [mul_left_comm (hAdams r (t + 1) (d + 1))]
          exact (add_eq_left.2 hzero).symm

theorem firstRowPlethysm_stable {r m d D n : ℕ} (hm : m ≤ d) (hD : d ≤ D)
    (w : Fin r → ℕ) (hw : ∀ j, w j < m + 1 + (r - 1)) :
    (firstRowPlethysm r d n * stripAlternant (weightStaircase r)).coeff (stripExponent w) =
      (firstRowPlethysm r D n * stripAlternant (weightStaircase r)).coeff (stripExponent w) := by
  induction D, hD using Nat.le_induction with
  | base => rfl
  | succ D hD ih =>
    exact ih.trans (firstRowPlethysm_stable_succ r D n w (fun j => (hw j).trans_le (by omega)))

/-- At fixed outer degree, increasing the inner degree preserves the actual
Schur multiplicity once the inner degree bounds the second row. -/
theorem schurMultiplicity_stable_inner {r d D n : ℕ} (lam Lam : Fin (r + 1) → ℕ)
    (hsize : ∑ i, lam i = n * d) (hSize : ∑ i, Lam i = n * D)
    (htail : ∀ i : Fin r, lam i.succ = Lam i.succ) (hbound : ∀ i : Fin r, lam i.succ ≤ d)
    (hD : d ≤ D) : schurMultiplicity n d lam = schurMultiplicity n D Lam := by
  rw [schurMultiplicity_firstRow lam hsize, schurMultiplicity_firstRow Lam hSize]
  simp_rw [← htail]
  rw [mul_assoc, mul_assoc]
  apply coeff_mul_congr_below (firstRowPlethysm_stable (m := d) (Nat.le_refl _) hD)
  intro j
  have hδ : weightStaircase r j ≤ r - 1 := Nat.sub_le _ _
  have hb := hbound j
  omega

end
end Foulkes.TailStability
