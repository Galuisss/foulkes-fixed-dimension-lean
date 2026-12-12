import Foulkes.Parts.CenteredLift

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial

noncomputable section

variable {L : Type*} [Field L]
variable {n t B : ℕ}

/-- The same linear substitution in each row. -/
def columnAction (n : ℕ) (A : Matrix (Fin t) (Fin t) L) : RowPolynomial L n t →ₐ[L] RowPolynomial L n t :=
  aeval (fun p : Fin n × Fin t => ∑ i, C (A i p.2) * X (p.1,i))

/-- The corresponding linear substitution in the polynomial algebra of one row. -/
def coordinateAction (A : Matrix (Fin t) (Fin t) L) : MvPolynomial (Fin t) L →ₐ[L] MvPolynomial (Fin t) L :=
  aeval (fun j => ∑ i, C (A i j) * X i)

theorem columnAction_rowRename (A : Matrix (Fin t) (Fin t) L) (j : Fin n) :
    (columnAction n A).comp (rename (fun i => (j,i))) =
      (rename (fun i => (j,i))).comp (coordinateAction A) := by
  apply algHom_ext
  intro i
  simp only [AlgHom.comp_apply, rename_X, columnAction, coordinateAction, aeval_X, map_sum,
    map_mul, rename_C]

theorem columnAction_centerRows (A : Matrix (Fin t) (Fin t) L) :
    (columnAction n A).comp (centerRows n t) = (centerRows n t).comp (columnAction n A) := by
  apply algHom_ext
  intro p
  simp only [AlgHom.comp_apply, centerRows, columnAction, aeval_X, map_sub, map_mul, map_sum, aeval_C]
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum]
  simp only [algebraMap_eq]
  ring

/-- Polarize a one-row polynomial by summing it over all rows. -/
def rowPolarization (n t : ℕ) : MvPolynomial (Fin t) L →ₗ[L] RowPolynomial L n t :=
  ∑ j : Fin n, (rename (fun i : Fin t => (j,i))).toLinearMap

theorem rowPolarization_apply (q : MvPolynomial (Fin t) L) :
    rowPolarization n t q = ∑ j : Fin n, rename (fun i => (j,i)) q := by
  simp only [rowPolarization, LinearMap.sum_apply, AlgHom.toLinearMap_apply]

theorem rowPolarization_monomial (e : Fin t →₀ ℕ) :
    rowPolarization n t (monomial e (1 : L)) = rowPowerSum n e :=
  rowPolarization_apply _

theorem columnAction_rowPolarization (A : Matrix (Fin t) (Fin t) L) (q : MvPolynomial (Fin t) L) :
    columnAction n A (rowPolarization n t q) =
      rowPolarization n t (coordinateAction A q) := by
  rw [rowPolarization_apply, map_sum, rowPolarization_apply]
  exact sum_congr rfl (fun j _ => DFunLike.congr_fun (columnAction_rowRename A j) q)

/-- Centered power sums transform by the ordinary substitution of their exponents. -/
theorem columnAction_centeredPowerSum (A : Matrix (Fin t) (Fin t) L) (e : PartIndex t 2 B) :
    columnAction n A (centeredPowerSum n t B e) =
      centerRows n t (rowPolarization n t (coordinateAction A (monomial e.val 1))) := by
  unfold centeredPowerSum
  rw [← rowPolarization_monomial]
  have h := DFunLike.congr_fun (columnAction_centerRows (n := n) A)
    (rowPolarization n t (monomial e.val (1 : L)))
  change columnAction n A (centerRows n t (rowPolarization n t (monomial e.val 1))) =
    centerRows n t (columnAction n A (rowPolarization n t (monomial e.val 1))) at h
  rw [h, columnAction_rowPolarization]

theorem coordinateAction_monomial_isHomogeneous (A : Matrix (Fin t) (Fin t) L) (e : Fin t →₀ ℕ) :
    (coordinateAction A (monomial e 1)).IsHomogeneous e.degree := by
  unfold coordinateAction
  simp only [monomial_eq, C_1, one_mul, Finsupp.prod, map_prod, map_pow, aeval_X]
  rw [Finsupp.degree_apply]
  apply IsHomogeneous.prod
  intro i _
  have h : (∑ j, C (A j i) * (X j : MvPolynomial (Fin t) L)).IsHomogeneous 1 := by
    exact IsHomogeneous.sum _ _ _ (fun j _ => (isHomogeneous_X L j).C_mul _)
  simpa only [one_mul] using h.pow (e i)

private def transformedPartIndex (A : Matrix (Fin t) (Fin t) L) (e : PartIndex t 2 B)
    (d : (coordinateAction A (monomial e.val 1)).support) : PartIndex t 2 B :=
  ⟨d.val, by
    have hd := (coordinateAction_monomial_isHomogeneous A e.val) (mem_support_iff.1 d.property)
    change Finsupp.weight (fun _ => (1 : ℕ)) d.val = e.val.degree at hd
    rw [← Finsupp.degree_eq_weight_one] at hd
    rw [hd]
    exact e.property⟩

/-- Matrix substitution on the polynomial algebra of nonsingleton letters. -/
def partCoordinateAction (B : ℕ) (A : Matrix (Fin t) (Fin t) L) :
    MvPolynomial (PartIndex t 2 B) L →ₐ[L] MvPolynomial (PartIndex t 2 B) L :=
  aeval (fun e => ∑ d : (coordinateAction A (monomial e.val 1)).support,
    C ((coordinateAction A (monomial e.val 1)).coeff d.val) * X (transformedPartIndex A e d))

/-- Evaluation at the centered power sums respects every linear column substitution. -/
theorem centeredPowerSum_aeval_equivariant (B : ℕ) (A : Matrix (Fin t) (Fin t) L) :
    (columnAction n A).comp (aeval (centeredPowerSum n t B)) =
      (aeval (centeredPowerSum n t B)).comp (partCoordinateAction B A) := by
  apply algHom_ext
  intro e
  simp only [AlgHom.comp_apply, aeval_X, columnAction_centeredPowerSum, partCoordinateAction,
    map_sum, map_mul, aeval_C]
  let q := coordinateAction A (monomial e.val 1)
  have hq : q = ∑ d : q.support, monomial d.val (q.coeff d.val) := by
    exact q.as_sum.trans (Finset.sum_coe_sort q.support (fun d => monomial d (q.coeff d))).symm
  change centerRows n t (rowPolarization n t q) =
    ∑ d : q.support, C (q.coeff d.val) * centeredPowerSum n t B (transformedPartIndex A e d)
  conv_lhs => rw [hq]
  simp only [map_sum]
  apply sum_congr rfl
  intro d _
  have hd : monomial d.val (q.coeff d.val) = q.coeff d.val • monomial d.val 1 := by
    rw [smul_eq_C_mul, C_mul_monomial, mul_one]
  rw [hd, map_smul, map_smul, rowPolarization_monomial, smul_eq_C_mul]
  rfl

end
end Foulkes.FixedScale.Parts
