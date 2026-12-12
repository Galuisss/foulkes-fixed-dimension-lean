import Foulkes.Parts.RowChartRank

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

noncomputable section

variable {L : Type*} [Field L] {n t : ℕ}

/-- The first row variables followed by the remaining row variables. -/
def rowSplitIndex (n t : ℕ) : Fin (n + 1) × Fin t ≃ Fin t ⊕ (Fin n × Fin t) where
  toFun p := Fin.cases (Sum.inl p.2) (fun i => Sum.inr (i,p.2)) p.1
  invFun := Sum.elim (fun j => (0,j)) (fun p => (p.1.succ,p.2))
  left_inv := fun ⟨i,j⟩ => by cases i using Fin.cases <;> rfl
  right_inv := by rintro (j | ⟨i,j⟩) <;> rfl

def splitLeadingRow (n t : ℕ) : RowPolynomial L (n + 1) t ≃+*
    MvPolynomial (Fin t) (RowPolynomial L n t) :=
  (renameEquiv L (rowSplitIndex n t)).toRingEquiv.trans (sumRingEquiv L _ _)

@[simp] theorem splitLeadingRow_C (c : L) : splitLeadingRow n t (C c) = C (C c) := by
  simp [splitLeadingRow]

@[simp] theorem splitLeadingRow_X_zero (j : Fin t) : splitLeadingRow (L := L) n t (X (0,j)) = X j := by
  simp [splitLeadingRow, rowSplitIndex]

@[simp] theorem splitLeadingRow_X_succ (i : Fin n) (j : Fin t) :
    splitLeadingRow (L := L) n t (X (i.succ,j)) = C (X (i,j)) := by
  simp [splitLeadingRow, rowSplitIndex]

/-- A permutation of the remaining rows extended by fixing the first row. -/
def extendRowPerm (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cons 0 (fun i => (σ i).succ)
  invFun := Fin.cons 0 (fun i => (σ.symm i).succ)
  left_inv := fun i => by cases i using Fin.cases <;> simp
  right_inv := fun i => by cases i using Fin.cases <;> simp

@[simp] theorem extendRowPerm_zero (σ : Equiv.Perm (Fin n)) : extendRowPerm σ 0 = 0 := rfl

@[simp] theorem extendRowPerm_succ (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    extendRowPerm σ i.succ = (σ i).succ := rfl

theorem splitLeadingRow_translateOtherRows (c : Fin t → L) (p : RowPolynomial L (n + 1) t) :
    splitLeadingRow n t (translateOtherRows 0 c p) =
      map (translateRows (fun i => C (c i))).toRingHom (splitLeadingRow n t p) := by
  have H : (splitLeadingRow (L := L) n t).toRingHom.comp (translateOtherRows (0 : Fin (n + 1)) c).toRingHom =
      (map (translateRows (fun i => (C (c i) : RowPolynomial L n t))).toRingHom).comp
        (splitLeadingRow n t).toRingHom := by
    apply ringHom_ext
    · intro a
      simp [translateOtherRows, translateRows, algebraMap_eq]
    · intro p
      obtain ⟨i,j⟩ := p
      cases i using Fin.cases <;> simp [translateOtherRows, translateRows, Fin.succ_ne_zero]
  exact DFunLike.congr_fun H p

theorem splitLeadingRow_rename_otherRows (σ : Equiv.Perm (Fin n)) (p : RowPolynomial L (n + 1) t) :
    splitLeadingRow n t (rename (rowPermutation (extendRowPerm σ)) p) =
      map (rename (rowPermutation σ)).toRingHom (splitLeadingRow n t p) := by
  have H : (splitLeadingRow (L := L) n t).toRingHom.comp (rename (rowPermutation (t := t) (extendRowPerm σ))).toRingHom =
      (map (rename (rowPermutation (t := t) σ) : RowPolynomial L n t →ₐ[L] RowPolynomial L n t).toRingHom).comp
        (splitLeadingRow n t).toRingHom := by
    apply ringHom_ext
    · intro a
      simp
    · intro p
      obtain ⟨i,j⟩ := p
      cases i using Fin.cases <;> simp [rowPermutation]
  exact DFunLike.congr_fun H p

theorem rowDegreePart_rename_otherRows (σ : Equiv.Perm (Fin n)) (p : RowPolynomial ℂ (n + 1) t) (d : ℕ) :
    rowDegreePart 0 d (rename (rowPermutation (extendRowPerm σ)) p) =
      rename (rowPermutation (extendRowPerm σ)) (rowDegreePart 0 d p) := by
  let w := rowWeight (t := t) (0 : Fin (n + 1))
  let f := rowPermutation (t := t) (extendRowPerm σ)
  have h (i : Fin (n + 1) × Fin t) : (X (f i) : RowPolynomial ℂ (n + 1) t).IsWeightedHomogeneous w (w i) := by
    have he : w (f i) = w i := by
      obtain ⟨i,j⟩ := i
      cases i using Fin.cases <;> simp [w, f, rowWeight, rowPermutation]
    rw [← he]
    exact isWeightedHomogeneous_X ℂ w (f i)
  simp only [rowDegreePart_eq_weightedHomogeneousComponent, rename_eq_aeval]
  symm
  exact aeval_weightedHomogeneousComponent w w (fun i => X (f i)) h d p

private theorem rowChartAction_translateMatrix (n : ℕ) (c : Fin t → ℂ) :
    rowChartAction n (translateMatrix c) = translateRows (fun j => C (c j)) := by
  apply algHom_ext
  intro p
  change (rowChartAction n (translateMatrix c)) (chartLetter p.1 p.2.succ) =
    translateRows (fun j => C (c j)) (chartLetter p.1 p.2.succ)
  rw [translateRows_chartLetter]
  change (rowChartAction n (translateMatrix c)) (X p) = _
  rw [rowChartAction, aeval_X]

/-- The coefficients in the distinguished row of the leading component are
row symmetric and translation invariant in the remaining rows. -/
theorem splitLeadingRow_top_coeff_invariant {d : ℕ} (tail : Fin t → ℕ)
    (p : RowPolynomial ℂ (n + 1) t) (hp : p ∈ rowChartSpace (n + 1) d tail) (e : Fin t →₀ ℕ) :
    let q := (splitLeadingRow n t (rowDegreePart 0 d p)).coeff e
    (∀ σ : Equiv.Perm (Fin n), rename (rowPermutation σ) q = q) ∧
      (∀ c : Fin t → ℂ, translateRows (fun j => C (c j)) q = q) := by
  let P := rowDegreePart 0 d p
  constructor
  · intro σ
    have he : rename (rowPermutation (extendRowPerm σ)) P = P := by
      rw [← rowDegreePart_rename_otherRows, hp.2.2.1 (extendRowPerm σ)]
    have HH := splitLeadingRow_rename_otherRows σ P
    rw [he] at HH
    have Hb := congrArg (fun q : MvPolynomial (Fin t) (RowPolynomial ℂ n t) => q.coeff e) HH
    rw [coeff_map] at Hb
    exact Hb.symm
  · intro c
    have hc := hp.2.2.2 (translateMatrix c) (translateMatrix_upper c) (translateMatrix_diagonal c)
    rw [rowChartAction_translateMatrix] at hc
    have he := topRowPart_invariant_other_rows (0 : Fin (n + 1)) d c p (fun e he => hp.2.1 e he 0) hc
    have HH := splitLeadingRow_translateOtherRows c P
    rw [he] at HH
    have Hb := congrArg (fun q : MvPolynomial (Fin t) (RowPolynomial ℂ n t) => q.coeff e) HH
    rw [coeff_map] at Hb
    exact Hb.symm

theorem splitLeadingRow_top_coeff_mem_centered {d : ℕ} (hn : 0 < n) (tail : Fin t → ℕ)
    (p : RowPolynomial ℂ (n + 1) t) (hp : p ∈ rowChartSpace (n + 1) d tail) (e : Fin t →₀ ℕ) (B : ℕ)
    (hB : ((splitLeadingRow n t (rowDegreePart 0 d p)).coeff e).totalDegree ≤ B) :
    (splitLeadingRow n t (rowDegreePart 0 d p)).coeff e ∈ Algebra.adjoin ℂ
      {q | ∃ m : Fin t →₀ ℕ, 2 ≤ m.degree ∧ m.degree ≤ B ∧ q = centerRows n t (rowPowerSum n m)} :=
  centered_rowInvariant_mem_adjoin hn _ B (splitLeadingRow_top_coeff_invariant tail p hp e).1
    (splitLeadingRow_top_coeff_invariant tail p hp e).2 hB

end
end Foulkes.FixedScale.Parts
