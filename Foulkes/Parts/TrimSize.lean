import Foulkes.Parts.CancelSingles

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

noncomputable section

variable {t a n : ℕ}

/-- The radial component of a regraded exponent. -/
def radialGrade (t : ℕ) : (Fin (t + 1) →₀ ℕ) →+ ℕ where
  toFun e := e 0
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem minGrade_regraded_part (m : Fin (t + 1) →₀ ℕ) :
    MinGrade (radialGrade t) m.degree (radialRegrade t (monomial m 1)) := by
  rw [radialRegrade_monomial]
  exact MinGrade.monomial (radialGrade t) (radialExponent t m) 1

private theorem minGrade_shifted_tail_part (m : Fin t →₀ ℕ) :
    MinGrade (radialGrade t) (m.degree - 1) (shiftedTailPart m) :=
  MinGrade.monomial (radialGrade t) (stripExponent (Fin.cons (m.degree - 1) (fun i : Fin t => m i))) 1

private def restrictPartIndex {B C : ℕ} (hBC : B ≤ C) :
    {m : PartIndex t 2 C // m.val.degree ≤ B} ≃ PartIndex t 2 B where
  toFun m := ⟨m.val.val, m.val.property.1, m.property⟩
  invFun m := ⟨⟨m.val, m.property.1, m.property.2.trans hBC⟩, m.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxHeartbeats 1000000 in
theorem geomProduct_size_agree {σ : Type*} {grade : (σ →₀ ℕ) →+ ℕ} {D B C : ℕ}
    (u : (Fin t →₀ ℕ) → MvPolynomial σ ℤ) (hBC : B ≤ C)
    (hu : ∀ m, B < m.degree → MinGrade grade (D + 1) (u m)) (N : ℕ) :
    AgreeThrough grade D (∏ m : PartIndex t 2 C, geomPrefix N (u m.val))
      (∏ m : PartIndex t 2 B, geomPrefix N (u m.val)) := by
  let S := PartIndex t 2 C
  let pred (m : S) := m.val.degree ≤ B
  let f (m : S) := geomPrefix N (u m.val)
  have hprod₁ : (∏ m : {m : S // pred m}, f m.val) = ∏ m : PartIndex t 2 B, geomPrefix N (u m.val) :=
    Fintype.prod_equiv (restrictPartIndex hBC) _ _ (fun _ => rfl)
  have hprod₂ : (∏ m : {m : S // pred m}, f m.val) * (∏ m : {m : S // ¬ pred m}, f m.val) =
      ∏ m : PartIndex t 2 C, geomPrefix N (u m.val) :=
    Fintype.prod_subtype_mul_prod_subtype pred f
  rw [← hprod₂, ← hprod₁]
  have h : AgreeThrough grade D (∏ m : {m : S // ¬ pred m}, f m.val) 1 := by
    have hz := AgreeThrough.prod (univ : Finset {m : S // ¬ pred m}) (fun m => f m.val) (fun _ => 1)
      (fun m _ => geomPrefix_agree_one D N _ (hu m.val.val (lt_of_not_ge m.property)))
    simpa only [prod_const_one] using hz
  have hh : AgreeThrough grade D (∏ m : {m : S // pred m}, f m.val)
      (∏ m : {m : S // pred m}, f m.val) := fun _ _ => rfl
  simpa only [mul_one] using hh.mul h

private theorem radial_ordinaryPartProduct (t N B : ℕ) :
    radialRegrade t (ordinaryPartProduct (t + 1) N B) =
      ∏ m : PartIndex (t + 1) 2 B, geomPrefix N (radialRegrade t (monomial m.val 1)) := by
  simp only [ordinaryPartProduct, map_prod, geomPrefix, map_sum, map_pow]

theorem ordinaryPartProduct_truncate_radial (t D N B : ℕ) (h : D ≤ B) :
    AgreeThrough (radialGrade t) D (radialRegrade t (ordinaryPartProduct (t + 1) N B))
      (radialRegrade t (ordinaryPartProduct (t + 1) N D)) := by
  simp only [radial_ordinaryPartProduct]
  exact geomProduct_size_agree _ h
    (fun m hm => (minGrade_regraded_part m).of_le (Nat.succ_le_of_lt hm)) N

theorem shiftedTailProduct_truncate_radial (t D N B : ℕ) (h : D + 1 ≤ B) :
    AgreeThrough (radialGrade t) D (shiftedTailProduct t N B) (shiftedTailProduct t N (D + 1)) := by
  simp only [shiftedTailProduct]
  exact geomProduct_size_agree _ h
    (fun m hm => (minGrade_shifted_tail_part m).of_le (by omega)) N

theorem ordinaryPartProduct_change_count (t D B N M : ℕ) (hN : D ≤ N) (hM : D ≤ M) :
    AgreeThrough (radialGrade t) D (radialRegrade t (ordinaryPartProduct (t + 1) N B))
      (radialRegrade t (ordinaryPartProduct (t + 1) M B)) := by
  simp only [radial_ordinaryPartProduct]
  apply AgreeThrough.prod
  intro m _
  have hm := (minGrade_regraded_part m.val).of_le ((by decide : 1 ≤ 2).trans m.property.1)
  intro e he
  exact ((geomPrefix_agree_count _ hm (le_refl D) hN) he).symm.trans
    ((geomPrefix_agree_count _ hm (le_refl D) hM) he)

/-- Both size caps can be replaced by any cutoff beyond the extracted radial degree. -/
theorem coeff_nonemptyParts_drop_size (μ : Fin (t + 1) → ℕ) (ha : 2 ≤ a)
    (hn : n ≤ ∑ i, μ i) {B : ℕ}
    (hshort : ((∑ i, μ i) - n) + (∑ i : Fin t, μ i.succ) ≤ n)
    (haD : ((∑ i, μ i) - n) + 1 ≤ a) (hBD : ((∑ i, μ i) - n) + 1 ≤ B) :
    (((∏ i : Fin (t + 1), (1 - X i)) * PowerSeries.coeff n (nonemptyParts (t + 1) a) *
      stripAlternant (weightStaircase (t + 1))).coeff (stripExponent (youngShifted μ))) =
      (radialRegrade t (ordinaryPartProduct (t + 1) B B) * shiftedTailProduct t n B *
        tailAlternant t).coeff (shiftedReadExponent n μ) := by
  rw [coeff_nonemptyParts_cancel_singletons μ ha hn hshort]
  let D := (∑ i, μ i) - n
  let N : MvPolynomial (Fin (t + 1)) ℤ := tailAlternant t
  have h₁ : AgreeThrough (radialGrade t) D (radialRegrade t (ordinaryPartProduct (t + 1) n (a - 1)))
      (radialRegrade t (ordinaryPartProduct (t + 1) B B)) := by
    intro e he
    have h₀ := ordinaryPartProduct_truncate_radial t D n (a - 1) (by omega) he
    have h₁ := ordinaryPartProduct_change_count t D D n B (by omega) (by omega) he
    have h₂ := ordinaryPartProduct_truncate_radial t D B B (by omega) he
    exact h₀.trans (h₁.trans h₂.symm)
  have h₂ : AgreeThrough (radialGrade t) D (shiftedTailProduct t n a) (shiftedTailProduct t n B) := by
    intro e he
    exact (shiftedTailProduct_truncate_radial t D n a haD he).trans
      (shiftedTailProduct_truncate_radial t D n B hBD he).symm
  exact ((h₁.mul h₂).mul (show AgreeThrough (radialGrade t) D N N from fun _ _ => rfl))
    (show radialGrade t (shiftedReadExponent n μ) ≤ D from le_rfl)

end
end Foulkes.FixedScale.Parts
