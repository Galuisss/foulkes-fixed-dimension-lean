import Foulkes.MarkedBinary.LaurentMatrix

namespace Foulkes.MarkedBinary.AffineCech

open Finset
open scoped BigOperators Classical
noncomputable section

variable {V K M : Type*} [Fintype V] [AddCommGroup M] [CommRing K]

/-- The integral total degree of a Laurent monomial. -/
def exponentDegree : (V → ℤ) →+ ℤ where
  toFun e := ∑ v, e v
  map_zero' := by simp
  map_add' e f := by simp [sum_add_distrib]

/-- Projection onto one integral homogeneous degree. -/
def degreePart (d : ℤ) : Laurent V M →+ Laurent V M :=
  Finsupp.filterAddHom (fun e => exponentDegree e = d)

@[simp] theorem degreePart_apply (d : ℤ) (p : Laurent V M) (e : V → ℤ) :
    degreePart d p e = if exponentDegree e = d then p e else 0 := rfl

theorem degreePart_local {n : ℕ} (d : ℤ) (f : (Fin n → V) → Laurent V M) (hf : IsLocal f) :
    IsLocal (degreePart d ∘ f) := by
  intro t e he
  simp [hf t e he]

theorem degreePart_degree {n : ℕ} (d : ℤ) (f : (Fin n → V) → Laurent V M) :
    HasDegree (degreePart d ∘ f) d := by
  intro t e he
  simp [exponentDegree,he]

theorem degreePart_eq_of_degree {n : ℕ} (d : ℤ) (f : (Fin n → V) → Laurent V M)
    (hf : HasDegree f d) : degreePart d ∘ f = f := by
  funext t
  ext e
  by_cases he : exponentDegree e = d
  · simp [he]
  · simp [he,hf t e he]

def laurentPart (d : ℤ) : LaurentRing V K →+ LaurentRing V K :=
  AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    ((degreePart d).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

@[simp] theorem laurentPart_coeff (d : ℤ) (p : LaurentRing V K) (e : V → ℤ) :
    (laurentPart d p).coeff e = if exponentDegree e = d then p.coeff e else 0 := rfl

omit [Fintype V] in
private theorem coeff_mul_eq_support_sum (p q : LaurentRing V K) (e : V → ℤ) :
    (p*q).coeff e = ∑ d ∈ p.coeff.support, p.coeff d * q.coeff (e-d) := by
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro d _
  change (∑ v ∈ q.coeff.support, if d+v=e then p.coeff d*q.coeff v else 0) = _
  rw [Finset.sum_eq_single (e-d)]
  · rw [show d+(e-d) = e by abel, ite_eq_left rfl]
  · intro v _ hv
    simp [show d+v ≠ e from fun h => hv (by rw [← h]; abel)]
  · intro h
    rw [Finsupp.notMem_support_iff.mp h, mul_zero, ite_self]

theorem laurentPart_mul {r s : ℤ} {p q : LaurentRing V K} (hp : LaurentHomogeneous r p) :
    laurentPart (r+s) (p*q) = p*laurentPart s q := by
  apply AddMonoidAlgebra.coeff_injective
  ext e
  rw [laurentPart_coeff]
  simp only [coeff_mul_eq_support_sum,laurentPart_coeff]
  by_cases he : exponentDegree e = r+s
  · rw [ite_eq_left he]
    apply Finset.sum_congr rfl
    intro d hd
    have hd' : exponentDegree d = r := by
      by_contra h
      exact (Finsupp.mem_support_iff.mp hd) (hp d h)
    simp [map_sub, he, hd']
  · rw [ite_eq_right he]
    symm
    apply Finset.sum_eq_zero
    intro d hd
    have hd' : exponentDegree d = r := by
      by_contra h
      exact (Finsupp.mem_support_iff.mp hd) (hp d h)
    have hn : exponentDegree (e-d) ≠ s := by
      rw [map_sub, hd']
      omega
    rw [ite_eq_right hn,mul_zero]

variable {I J : Type*} [Fintype I] [Fintype J]

private theorem laurentCoordinates_degreePart (d : ℤ) (p : Laurent V (I → K)) (i : I) :
    laurentCoordinates (degreePart d p) i = laurentPart d (laurentCoordinates p i) := by
  apply AddMonoidAlgebra.coeff_injective
  ext e
  by_cases he : exponentDegree e = d <;> simp [he]

/-- Homogeneous matrix entries commute with degree projection with the
appropriate shift. -/
theorem laurentMatrix_degreePart {r s : ℤ} (A : Matrix J I (LaurentRing V K))
    (hA : ∀ j i, LaurentHomogeneous r (A j i)) (p : Laurent V (I → K)) :
    degreePart (r+s) (laurentMatrix A p) = laurentMatrix A (degreePart s p) := by
  apply laurentCoordinates.injective
  funext j
  rw [laurentCoordinates_degreePart,laurentCoordinates_laurentMatrix,
    laurentCoordinates_laurentMatrix]
  simp only [Matrix.mulVec,dotProduct, map_sum,laurentCoordinates_degreePart]
  exact Finset.sum_congr rfl (fun i _ => laurentPart_mul (hA j i))

end
end Foulkes.MarkedBinary.AffineCech
