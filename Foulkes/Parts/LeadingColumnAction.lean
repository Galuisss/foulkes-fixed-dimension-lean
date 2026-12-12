import Foulkes.Parts.LeadingRowLift

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

noncomputable section

variable {n t : ℕ}

/-- Column substitution on a distinguished row with polynomial coefficients from the other rows. -/
def splitColumnAction (n : ℕ) (A : Matrix (Fin t) (Fin t) ℂ) :
    MvPolynomial (Fin t) (RowPolynomial ℂ n t) →ₐ[ℂ] MvPolynomial (Fin t) (RowPolynomial ℂ n t) :=
  { eval₂Hom (C.comp (columnAction n A).toRingHom) (fun j =>
      ∑ k, C (C (A k j)) * X k) with
    commutes' := fun c => by
      change eval₂Hom _ _ (C (C c)) = C (C c)
      rw [eval₂Hom_C, RingHom.comp_apply]
      change C (columnAction n A (C c)) = C (C c)
      rw [columnAction, aeval_C, algebraMap_eq] }

@[simp] theorem splitColumnAction_C (A : Matrix (Fin t) (Fin t) ℂ) (p : RowPolynomial ℂ n t) :
    splitColumnAction n A (C p) = C (columnAction n A p) := eval₂Hom_C _ _ _

@[simp] theorem splitColumnAction_X (A : Matrix (Fin t) (Fin t) ℂ) (i : Fin t) :
    splitColumnAction n A (X i) = ∑ j, C (C (A j i)) * X j := eval₂Hom_X' _ _ _

theorem splitLeadingRow_columnAction (A : Matrix (Fin t) (Fin t) ℂ) (p : RowPolynomial ℂ (n + 1) t) :
    splitLeadingRow n t (columnAction (n + 1) A p) = splitColumnAction n A (splitLeadingRow n t p) := by
  have h : (splitLeadingRow (L := ℂ) n t).toRingHom.comp (columnAction (n + 1) A).toRingHom =
      (splitColumnAction n A).toRingHom.comp (splitLeadingRow n t).toRingHom := by
    apply ringHom_ext
    · intro c
      simp [columnAction]
    · rintro ⟨i,j⟩
      cases i using Fin.cases
      · simp [columnAction]
      · simp [columnAction]
  exact DFunLike.congr_fun h p

theorem splitColumnAction_lift_head (A : Matrix (Fin t) (Fin t) ℂ) (p : MvPolynomial (Fin t) ℂ) :
    splitColumnAction n A (map C p) = map C (coordinateAction A p) := by
  have h : (splitColumnAction n A).toRingHom.comp (map C) =
      (map (C : ℂ →+* RowPolynomial ℂ n t)).comp (coordinateAction A).toRingHom := by
    apply ringHom_ext
    · intro c
      simp [columnAction, coordinateAction]
    · intro j
      simp [coordinateAction]
  exact DFunLike.congr_fun h p

theorem rowDegreePart_columnAction (j : Fin n) (d : ℕ) (A : Matrix (Fin t) (Fin t) ℂ)
    (p : RowPolynomial ℂ n t) :
    rowDegreePart j d (columnAction n A p) = columnAction n A (rowDegreePart j d p) := by
  let w := rowWeight (t := t) j
  let X' (p : Fin n × Fin t) : RowPolynomial ℂ n t := ∑ i, C (A i p.2) * X (p.1,i)
  have h (p : Fin n × Fin t) : (X' p).IsWeightedHomogeneous w (w p) := by
    apply IsWeightedHomogeneous.sum
    intro i _
    exact (isWeightedHomogeneous_X ℂ w (p.1,i)).C_mul _
  simp only [rowDegreePart_eq_weightedHomogeneousComponent, columnAction]
  symm
  exact aeval_weightedHomogeneousComponent w w X' h d p

private def tailBlockMatrix (A : Matrix (Fin t) (Fin t) ℂ) : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ :=
  Matrix.of (Fin.cases (Fin.cons 1 0) (fun i => Fin.cons 0 (A i)))

private theorem tailBlockMatrix_upper (A : Matrix (Fin t) (Fin t) ℂ) (hA : A.IsUpperTriangular) :
    (tailBlockMatrix A).IsUpperTriangular := by
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (lt_irrefl _ h).elim
  · exact (not_lt_of_ge (Fin.zero_le _) h).elim
  · rfl
  · exact hA (Fin.succ_lt_succ_iff.1 h)

private theorem tailBlockMatrix_diagonal (A : Matrix (Fin t) (Fin t) ℂ) (hA : ∀ i, A i i = 1) (i : Fin (t + 1)) :
    tailBlockMatrix A i i = 1 := by
  cases i using Fin.cases
  · rfl
  · exact hA _

theorem rowChartAction_tailBlockMatrix (n : ℕ) (A : Matrix (Fin t) (Fin t) ℂ) :
    rowChartAction n (tailBlockMatrix A) = columnAction n A := by
  apply algHom_ext
  rintro ⟨i,j⟩
  simp only [rowChartAction, columnAction, aeval_X, Fin.sum_univ_succ, tailBlockMatrix, Matrix.of_apply,
    Fin.cases_zero, Fin.cases_succ, Fin.cons_succ, Pi.zero_apply, C_0, zero_mul, zero_add, chartLetter]

/-- The leading component is fixed by upper unitriangular substitutions of the tail coordinates. -/
theorem splitLeadingRow_top_columnFixed {d : ℕ} (tail : Fin t → ℕ)
    (p : RowPolynomial ℂ (n + 1) t) (hp : p ∈ rowChartSpace (n + 1) d tail)
    (A : Matrix (Fin t) (Fin t) ℂ) (hA : A.IsUpperTriangular) (hd : ∀ j, A j j = 1) :
    splitColumnAction n A (splitLeadingRow n t (rowDegreePart 0 d p)) =
      splitLeadingRow n t (rowDegreePart 0 d p) := by
  have h := hp.2.2.2 (tailBlockMatrix A) (tailBlockMatrix_upper A hA) (tailBlockMatrix_diagonal A hd)
  rw [rowChartAction_tailBlockMatrix] at h
  rw [← splitLeadingRow_columnAction, ← rowDegreePart_columnAction, h]

private theorem columnAction_diagonal_eq (z : Fin t → ℂ) :
    columnAction n (Matrix.diagonal z) =
      aeval (fun p : Fin n × Fin t => C (z p.2) * X p) := by
  apply algHom_ext
  intro p
  simp only [columnAction, aeval_X]
  rw [sum_eq_single p.2]
  · simp
  · intro i _ hi
    simp [Matrix.diagonal_apply_ne _ hi]
  · simp

private theorem aeval_diagonal_monomial {σ : Type*} [Fintype σ] (z : σ → ℂ) (e : σ →₀ ℕ) (c : ℂ) :
    aeval (fun i => C (z i) * X i) (monomial e c) = C (∏ i, z i ^ e i) * monomial e c := by
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [mul_pow, ← map_pow]
  rw [prod_mul_distrib, ← map_prod C]
  conv_rhs => rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  ring

theorem columnAction_diagonal_eigen (z : Fin t → ℂ) (p : RowPolynomial ℂ n t) (tail : Fin t → ℕ)
    (hp : p.IsWeightedHomogeneous (columnWeight n t) (stripExponent tail)) :
    columnAction n (Matrix.diagonal z) p = (∏ i, z i ^ tail i) • p := by
  rw [columnAction_diagonal_eq]
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, smul_sum]
  apply sum_congr rfl
  intro e he
  rw [aeval_diagonal_monomial, smul_eq_C_mul]
  congr 2
  rw [Fintype.prod_prod_type' (f := fun i j => z j ^ e (i,j)), prod_comm]
  apply prod_congr rfl
  intro i _
  rw [prod_pow_eq_pow_sum, ← columnWeight_eq_columnSum, hp (mem_support_iff.1 he), stripExponent_apply]

/-- The leading component has the prescribed diagonal character. -/
theorem splitLeadingRow_top_diagonal_eigen {d : ℕ} (tail : Fin t → ℕ)
    (p : RowPolynomial ℂ (n + 1) t) (hp : p ∈ rowChartSpace (n + 1) d tail) (z : Fin t → ℂ) :
    splitColumnAction n (Matrix.diagonal z) (splitLeadingRow n t (rowDegreePart 0 d p)) =
      (∏ i, z i ^ tail i) • splitLeadingRow n t (rowDegreePart 0 d p) := by
  let c := ∏ i, z i ^ tail i
  let q := rowDegreePart (0 : Fin (n + 1)) d p
  have he : columnAction (n + 1) (Matrix.diagonal z) p = c • p :=
    columnAction_diagonal_eigen z p tail hp.1
  have hq : columnAction (n + 1) (Matrix.diagonal z) q = c • q := by
    change columnAction (n + 1) (Matrix.diagonal z) (rowDegreePart 0 d p) = c • rowDegreePart 0 d p
    rw [← rowDegreePart_columnAction, he, rowDegreePart_eq_weightedHomogeneousComponent,
      rowDegreePart_eq_weightedHomogeneousComponent, map_smul]
  change splitColumnAction n (Matrix.diagonal z) (splitLeadingRow n t q) = c • splitLeadingRow n t q
  rw [← splitLeadingRow_columnAction, hq, smul_eq_C_mul, map_mul, splitLeadingRow_C]
  have hc : (C c : RowPolynomial ℂ n t) = algebraMap ℂ (RowPolynomial ℂ n t) c := rfl
  rw [C_mul', hc, IsScalarTower.algebraMap_smul]

end
end Foulkes.FixedScale.Parts
