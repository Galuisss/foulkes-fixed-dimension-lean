import Foulkes.FixedScale.Shift

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

noncomputable section

private def interlaceEntry {t : ℕ} (u : Fin (t + 1) → ℕ) (w : ℕ) (j : Fin (t + 1)) : Prop :=
  u j ≤ w ∧ ∀ i : Fin t, j = i.succ → w < u i.castSucc

/-- Difference consecutive columns of the degree-one strip determinant. -/
private theorem stripKernel_one_eq_interlace_det {t : ℕ} (w u : Fin (t + 1) → ℕ) (hu : StrictAnti u) :
    stripKernel 1 w u = (Matrix.of fun i j => if interlaceEntry u (w i) j then (1 : ℤ) else 0).det := by
  let A := Matrix.of fun i j : Fin (t + 1) => if u j ≤ w i then (1 : ℤ) else 0
  let S := Matrix.of fun j k : Fin (t + 1) => if j.val + 1 = k.val then (1 : ℤ) else 0
  have htri : (1 - S).IsUpperTriangular := by
    intro j k hjk
    have hne : j ≠ k := ne_of_gt hjk
    have hval : k.val < j.val := hjk
    simp [S, hne, show j.val + 1 ≠ k.val by omega]
  have hdet : (1 - S).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    simp [S]
  rw [stripKernel_eq_indicator_det]
  simp only [stripEntry, Nat.mod_one, and_true]
  change A.det = _
  calc
    A.det = (A * (1 - S)).det := by rw [Matrix.det_mul, hdet, mul_one]
    _ = _ := ?_
  congr 1
  ext i j : 1
  rw [mul_sub, mul_one]
  simp only [Matrix.sub_apply, Matrix.mul_apply, S, Matrix.of_apply]
  cases j using Fin.cases with
  | zero =>
    have hz (j : Fin t) : (0 : Fin (t + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    simp [A, interlaceEntry, hz]
  | succ j =>
    have hvan (s : Fin (t + 1)) (hs : s ≠ j.castSucc) : s.val + 1 ≠ j.succ.val := by
      intro h
      apply hs
      apply Fin.ext
      simp only [Fin.val_castSucc]
      simp only [Fin.val_succ] at h
      omega
    rw [sum_eq_single j.castSucc]
    · have hdiff : u j.succ < u j.castSucc := hu Fin.castSucc_lt_succ
      simp only [Fin.val_castSucc, Fin.val_succ, ite_true, mul_one, A, Matrix.of_apply]
      have he : interlaceEntry u (w i) j.succ ↔ u j.succ ≤ w i ∧ w i < u j.castSucc := by
        simp [interlaceEntry]
      rw [he]
      by_cases hj : u j.succ ≤ w i
      · by_cases hk : u j.castSucc ≤ w i
        · simp [hj, hk, not_lt_of_ge hk]
        · simp [hj, hk, lt_of_not_ge hk]
      · have hk : ¬ u j.castSucc ≤ w i := fun h => hj (hdiff.le.trans h)
        simp [hj, hk]
    · intro s _ hs; rw [ite_eq_right (hvan s hs), mul_zero]
    · simp

private theorem interlace_matching_eq_one {t : ℕ} {w u : Fin (t + 1) → ℕ}
    (hw : StrictAnti w) (hu : StrictAnti u) (σ : Equiv.Perm (Fin (t + 1)))
    (hp : ∀ j, interlaceEntry u (w (σ j)) j) : σ = 1 := by
  have hs : StrictMono σ := by
    intro i j hij
    have hj : j ≠ 0 := ne_of_gt ((Fin.zero_le i).trans_lt hij)
    obtain ⟨q,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    have hil : i ≤ q.castSucc := by
      change i.val ≤ q.val
      change i.val < q.val + 1 at hij
      omega
    have hlt := ((hp q.succ).2 q rfl).trans_le ((hu.antitone hil).trans (hp i).1)
    exact hw.lt_iff_gt.mp hlt
  exact Equiv.ext fun i => congrFun hs.eq_id i

/-- The degree-one strip determinant is the indicator of interlacing. -/
theorem stripKernel_one_eq_interlaces {t : ℕ} (w u : Fin (t + 1) → ℕ)
    (hw : StrictAnti w) (hu : StrictAnti u) :
    stripKernel 1 w u = if (∀ i, u i ≤ w i) ∧ (∀ i : Fin t, w i.succ < u i.castSucc) then 1 else 0 := by
  rw [stripKernel_one_eq_interlace_det w u hu, Matrix.det_apply,
    sum_eq_single (1 : Equiv.Perm (Fin (t + 1)))]
  · have he : (∀ j, interlaceEntry u (w j) j) ↔
        (∀ i, u i ≤ w i) ∧ (∀ i : Fin t, w i.succ < u i.castSucc) := by
      refine ⟨fun h => ⟨fun j => (h j).1, fun i => (h i.succ).2 i rfl⟩, ?_⟩
      rintro ⟨h₁,h₂⟩ j
      refine ⟨h₁ j, fun i hi => ?_⟩
      simpa only [hi] using h₂ i
    simp only [Matrix.of_apply, Equiv.Perm.one_apply, prod_boole, mem_univ, true_implies, he,
      map_one, one_smul]
  · intro σ _ hσ
    obtain ⟨j,hj⟩ : ∃ j, ¬ interlaceEntry u (w (σ j)) j := by
      by_contra! h
      exact hσ (interlace_matching_eq_one hw hu σ h)
    have hz : (∏ j, (if interlaceEntry u (w (σ j)) j then (1 : ℤ) else 0)) = 0 :=
      prod_eq_zero (mem_univ j) (ite_eq_right hj)
    simp [hz]
  · simp

private theorem hAdams_isHomogeneous (t i k : ℕ) : (hAdams t i k).IsHomogeneous (i * k) := by
  unfold hAdams
  refine IsHomogeneous.sum _ _ _ (fun e he => isHomogeneous_monomial _ ?_)
  simp [Finsupp.degree_eq_sum, ← mul_sum, (mem_piAntidiag.1 he).1]

private theorem shift_interlaces_iff {t : ℕ} (μ ρ : Fin (t + 1) → ℕ) (k : ℕ)
    (hρ : Antitone ρ) (hdeg : (∑ i, ρ i) + k = ∑ i, μ i) :
    ((∀ i, youngShifted ρ i ≤ youngShifted μ i) ∧
      (∀ i : Fin t, youngShifted μ i.succ < youngShifted ρ i.castSucc)) ↔ Horizontal μ ρ k := by
  have hδ (i : Fin t) : weightStaircase (t + 1) i.castSucc =
      weightStaircase (t + 1) i.succ + 1 := by
    have hi := i.isLt
    simp only [weightStaircase, Fin.val_castSucc, Fin.val_succ]
    omega
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨hρ, fun i => Nat.le_of_add_le_add_right (h₁ i), fun i => ?_, hdeg⟩
    have hi := h₂ i
    simp only [youngShifted, hδ] at hi
    omega
  · intro h
    refine ⟨fun i => Nat.add_le_add_right (h.below i) _, fun i => ?_⟩
    have hi := h.interlaces i
    simp only [youngShifted, hδ]
    omega

/-- Pieri's horizontal-strip coefficient, in the finite alternant convention. -/
theorem coeff_hAdams_mul_shiftedAlternant {t : ℕ} (μ ρ : Fin (t + 1) → ℕ) (k : ℕ)
    (hμ : Antitone μ) (hρ : Antitone ρ) :
    (hAdams (t + 1) 1 k * stripAlternant (youngShifted ρ)).coeff (stripExponent (youngShifted μ)) =
      if Horizontal μ ρ k then 1 else 0 := by
  by_cases hdeg : (∑ i, ρ i) + k = ∑ i, μ i
  · rw [coeff_hAdams_mul_alternant (by decide) _ _ (by
      simp only [youngShifted, sum_add_distrib, one_mul]; omega),
      stripKernel_one_eq_interlaces _ _ (youngShifted_strictAnti μ hμ) (youngShifted_strictAnti ρ hρ)]
    simp only [shift_interlaces_iff μ ρ k hρ hdeg]
  · rw [ite_eq_right (fun h : Horizontal μ ρ k => hdeg h.size)]
    apply ((hAdams_isHomogeneous (t + 1) 1 k).mul (stripAlternant_isHomogeneous _)).coeff_eq_zero
    simp only [Finsupp.degree_eq_sum, stripExponent_apply, youngShifted, sum_add_distrib, one_mul]
    omega

end
end Foulkes.FixedScale.Parts
