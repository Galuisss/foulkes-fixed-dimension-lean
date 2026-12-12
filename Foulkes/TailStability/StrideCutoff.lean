import Foulkes.TailStability.FirstRow

namespace Foulkes.TailStability

open scoped BigOperators
open Finset MvPolynomial Foulkes.Finite

private theorem stripEntry_sub_stride {i w u : ℕ} (hi : 0 < i) :
    stripEntry i w u - stripEntry i w (u + i) = if w = u then 1 else 0 := by
  have hb : (∃ t : ℕ, w = u + i * t) ↔ w = u ∨ ∃ t : ℕ, w = u + i + i * t := by
    constructor
    · rintro ⟨t, ht⟩
      cases t with
      | zero => exact Or.inl (by simpa using ht)
      | succ t => exact Or.inr ⟨t, by rw [ht, Nat.mul_succ]; omega⟩
    · rintro (rfl | ⟨t, ht⟩)
      · exact ⟨0, by simp⟩
      · exact ⟨t + 1, by rw [ht, Nat.mul_succ]; omega⟩
  rw [stripEntry_eq_ite_exists, stripEntry_eq_ite_exists, hb]
  by_cases h : w = u
  · subst w
    have hn : ¬ ∃ t : ℕ, u = u + i + i * t := by rintro ⟨t, ht⟩; omega
    simp [hn]
  · by_cases hs : ∃ t : ℕ, w = u + i + i * t
    · rw [ite_eq_left (Or.inr hs), ite_eq_left hs, ite_eq_right h, sub_self]
    · rw [ite_eq_right (not_or.mpr ⟨h, hs⟩), ite_eq_right hs, ite_eq_right h, sub_self]

/-- In the stride determinant, adjacent columns in a residue class subtract
to a column supported at a single exponent. -/
private theorem stripKernel_eq_det_steps {r i : ℕ} (hi : 0 < i) (w : Fin r → ℕ) :
    stripKernel i w (weightStaircase r) =
      (Matrix.of fun j k : Fin r => if k.val < i then stripEntry i (w j) (weightStaircase r k)
        else if w j = weightStaircase r k then (1 : ℤ) else 0).det := by
  classical
  let A := Matrix.of fun j k : Fin r => stripEntry i (w j) (weightStaircase r k)
  let S := Matrix.of fun j k : Fin r => if j.val + i = k.val then (1 : ℤ) else 0
  have htri : (1 - S).IsUpperTriangular := by
    intro j k hjk
    have hne : j ≠ k := ne_of_gt hjk
    have hval : k.val < j.val := hjk
    simp [S, hne, show j.val + i ≠ k.val by omega]
  have hdet : (1 - S).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    simp [S, hi.ne']
  rw [stripKernel_eq_indicator_det]
  change A.det = _
  calc
    A.det = (A * (1 - S)).det := by rw [Matrix.det_mul, hdet, mul_one]
    _ = _ := ?_
  congr 1
  ext j k : 1
  rw [mul_sub, mul_one]
  simp only [Matrix.sub_apply, Matrix.mul_apply, S, Matrix.of_apply]
  by_cases hk : k.val < i
  · simp [A, hk, show ∀ s : Fin r, s.val + i ≠ k.val by intro s; omega]
  · let v : Fin r := ⟨k.val - i, by have h := k.isLt; omega⟩
    have hv : v.val + i = k.val := by dsimp [v]; omega
    have hvan (s : Fin r) (hs : s ≠ v) : s.val + i ≠ k.val := by
      intro he
      exact hs (Fin.ext (by omega))
    rw [sum_eq_single v]
    · simp only [hk, ite_false, hv, ite_true, mul_one, A, Matrix.of_apply]
      have hv' : weightStaircase r v = weightStaircase r k + i := by
        have h := k.isLt
        simp only [weightStaircase]
        omega
      rw [hv', stripEntry_sub_stride hi]
    · intro s _ hs; simp [hvan s hs]
    · simp

private theorem stripKernel_staircase_eq_zero {r i k : ℕ} (hi : 0 < i) (hk : 0 < k)
    (w : Fin r → ℕ) (hdeg : (∑ j, w j) = (∑ j, weightStaircase r j) + i * k)
    (hw : ∀ j, w j < k + (r - 1)) : stripKernel i w (weightStaircase r) = 0 := by
  classical
  let B := Matrix.of fun j l : Fin r => if l.val < i then stripEntry i (w j) (weightStaircase r l)
    else if w j = weightStaircase r l then (1 : ℤ) else 0
  rw [stripKernel_eq_det_steps hi]
  change B.det = 0
  by_contra hn
  rw [Matrix.det_apply] at hn
  obtain ⟨σ, _, hσ⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hprod : (∏ j, B (σ j) j) ≠ 0 := fun hz => hσ (by rw [hz]; simp)
  have hentry (j : Fin r) : B (σ j) j ≠ 0 := prod_ne_zero_iff.1 hprod j (mem_univ j)
  have hrow (j : Fin r) : ∃ m : ℕ, w (σ j) = weightStaircase r j + i * m ∧ (m ≠ 0 → j.val < i) := by
    have h := hentry j
    by_cases hj : j.val < i
    · simp only [B, Matrix.of_apply, hj, ite_true, stripEntry_eq_ite_exists] at h
      split_ifs at h with he
      · obtain ⟨m, hm⟩ := he
        exact ⟨m, hm, fun _ => hj⟩
      · exact (h rfl).elim
    · simp only [B, Matrix.of_apply, hj, ite_false] at h
      split_ifs at h with he
      · exact ⟨0, by simpa using he, fun hn => (hn rfl).elim⟩
      · exact (h rfl).elim
  choose m hm hmi using hrow
  have hm_sum : ∑ j, m j = k := by
    have he : (∑ j, w (σ j)) = (∑ j, weightStaircase r j) + i * ∑ j, m j := by
      simp_rw [hm (j := _)]
      rw [sum_add_distrib, ← mul_sum]
    rw [Equiv.sum_comp, hdeg] at he
    exact (Nat.eq_of_mul_eq_mul_left hi (Nat.add_left_cancel he)).symm
  let code (p : Σ j : Fin r, Fin (m j)) : ℕ := i * p.2.val.succ - p.1.val - 1
  have hcode_lo (p : Σ j : Fin r, Fin (m j)) : p.1.val < i * p.2.val.succ := by
    have hp := p.2.isLt
    exact (hmi p.1 (by omega)).trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hcode_lt (p : Σ j : Fin r, Fin (m j)) : code p < k - 1 := by
    have hz := hw (σ p.1)
    rw [hm p.1] at hz
    have hp := p.1.isLt
    have hle := Nat.mul_le_mul_left i (Nat.succ_le_of_lt p.2.isLt)
    have hlo := hcode_lo p
    simp only [weightStaircase] at hz
    dsimp [code]
    simp only [Nat.succ_eq_add_one] at hle hlo ⊢
    omega
  let f (p : Σ j : Fin r, Fin (m j)) : Fin (k - 1) := ⟨code p, hcode_lt p⟩
  have hfinj : Function.Injective f := by
    intro p q h
    have he : code p = code q := congrArg Fin.val h
    have hp := hcode_lo p
    have hq := hcode_lo q
    have hpi := hmi p.1 (Nat.ne_of_gt (Nat.zero_lt_of_lt p.2.isLt))
    have hqi := hmi q.1 (Nat.ne_of_gt (Nat.zero_lt_of_lt q.2.isLt))
    dsimp [code] at he
    simp only [Nat.succ_eq_add_one] at hp hq he
    have ha : p.2.val = q.2.val := by
      by_contra! hne
      obtain hlt | hlt := lt_or_gt_of_ne hne
      · have hmul := Nat.mul_le_mul_left i (Nat.succ_le_succ (Nat.succ_le_of_lt hlt))
        rw [Nat.mul_succ i p.2.val.succ] at hmul
        simp only [Nat.succ_eq_add_one] at hmul
        omega
      · have hmul := Nat.mul_le_mul_left i (Nat.succ_le_succ (Nat.succ_le_of_lt hlt))
        rw [Nat.mul_succ i q.2.val.succ] at hmul
        simp only [Nat.succ_eq_add_one] at hmul
        omega
    have hb : p.1 = q.1 := Fin.ext (by rw [ha] at he hp; omega)
    cases p with
    | mk j s =>
      cases q with
      | mk l t =>
        dsimp at hb ha
        subst l
        exact congrArg (Sigma.mk j) (Fin.ext ha)
  have hcard := Fintype.card_le_of_injective f hfinj
  simp only [Fintype.card_sigma, Fintype.card_fin, hm_sum] at hcard
  omega

private theorem hAdams_isHomogeneous (r i k : ℕ) : (hAdams r i k).IsHomogeneous (i * k) := by
  unfold hAdams
  refine IsHomogeneous.sum _ _ _ (fun α hα => isHomogeneous_monomial _ ?_)
  simp [Finsupp.degree_eq_sum, ← mul_sum, (mem_piAntidiag.1 hα).1]

/-- The degree-`k` Adams alphabet contributes only exponents with some
coordinate at least `k + r - 1` after multiplication by the Weyl denominator. -/
theorem coeff_hAdams_mul_staircase_eq_zero {r i k : ℕ} (hi : 0 < i) (hk : 0 < k)
    (w : Fin r → ℕ) (hw : ∀ j, w j < k + (r - 1)) :
    (hAdams r i k * stripAlternant (weightStaircase r)).coeff (stripExponent w) = 0 := by
  by_cases hdeg : (∑ j, w j) = (∑ j, weightStaircase r j) + i * k
  · rw [coeff_hAdams_mul_alternant hi w _ hdeg]
    exact stripKernel_staircase_eq_zero hi hk w hdeg hw
  · apply ((hAdams_isHomogeneous r i k).mul (stripAlternant_isHomogeneous _)).coeff_eq_zero
    simpa [Finsupp.degree_eq_sum, add_comm (i * k)] using hdeg

end Foulkes.TailStability
