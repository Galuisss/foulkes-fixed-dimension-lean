import Foulkes.MarkedBinary.LaurentCharts
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace Foulkes.MarkedBinary.AffineCech

open Finset Matrix
open scoped BigOperators Classical

noncomputable section

variable {V K I J : Type*} [CommRing K] [Fintype I]

/-- Coordinates identify Laurent polynomials with vector coefficients with
vectors of scalar Laurent polynomials. -/
def laurentCoordinates : Laurent V (I → K) ≃+ (I → LaurentRing V K) where
  toFun p i := AddMonoidAlgebra.ofCoeff (p.mapRange (fun x => x i) rfl)
  invFun p := ∑ i : I, (p i).coeff.mapRange (Pi.single i) (Pi.single_zero i)
  left_inv p := by
    ext e i
    simp only [Finsupp.finsetSum_apply,Finsupp.mapRange_apply]
    simp [Pi.single_apply]
  right_inv p := by
    funext i
    apply AddMonoidAlgebra.coeff_injective
    ext e
    simp only [Finsupp.mapRange_apply,Finsupp.finsetSum_apply]
    simp [Pi.single_apply]
  map_add' p q := by
    funext i
    apply AddMonoidAlgebra.coeff_injective
    ext e
    simp

@[simp] theorem laurentCoordinates_apply_coeff (p : Laurent V (I → K)) (i : I) (e : V → ℤ) :
    (laurentCoordinates p i).coeff e = p e i := rfl

@[simp] theorem laurentCoordinates_symm_coeff (p : I → LaurentRing V K) (i : I) (e : V → ℤ) :
    laurentCoordinates.symm p e i = (p i).coeff e := by
  rw [← laurentCoordinates_apply_coeff,AddEquiv.apply_symm_apply]

variable [Fintype J]

def laurentMatrix (A : Matrix J I (LaurentRing V K)) :
    Laurent V (I → K) →+ Laurent V (J → K) :=
  laurentCoordinates.symm.toAddMonoidHom.comp (A.toLin'.toAddMonoidHom.comp
    laurentCoordinates.toAddMonoidHom)

@[simp] theorem laurentCoordinates_laurentMatrix (A : Matrix J I (LaurentRing V K))
    (p : Laurent V (I → K)) :
    laurentCoordinates (laurentMatrix A p) = A *ᵥ laurentCoordinates p := by
  simp [laurentMatrix,Matrix.toLin'_apply']

theorem laurentMatrix_comp {J' : Type*} [Fintype J']
    (A : Matrix J' J (LaurentRing V K)) (B : Matrix J I (LaurentRing V K)) :
    (laurentMatrix A).comp (laurentMatrix B) = laurentMatrix (A*B) := by
  apply AddMonoidHom.ext
  intro p
  apply laurentCoordinates.injective
  simp [Matrix.mulVec_mulVec]

/-- A matrix defined on a chart intersection preserves local support. -/
theorem laurentMatrix_local {n : ℕ} (A : Matrix J I (MvPolynomial V K))
    (f : (Fin n → V) → Laurent V (I → K)) (hf : IsLocal f) :
    IsLocal (laurentMatrix (A.map inLaurent) ∘ f) := by
  intro t e he
  funext j
  have h (i : I) : ∀ v, ¬ Admissible t v → (laurentCoordinates (f t) i).coeff v = 0 := by
    intro v hv
    simp [hf t v hv]
  choose q hq using fun i => exists_chartToLaurent_eq (laurentCoordinates (f t) i) (h i)
  let B : Matrix J I (ChartRing t K) := A.map (inChart t)
  have hB : chartToLaurent t ((B *ᵥ q) j) =
      ((A.map inLaurent) *ᵥ laurentCoordinates (f t)) j := by
    simp only [B,mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply,
      chartToLaurent_inChart,hq]
  rw [← laurentCoordinates_apply_coeff,Function.comp_apply,laurentCoordinates_laurentMatrix,← hB]
  exact chartToLaurent_coeff_zero t _ e he

variable [Fintype V]

/-- Homogeneous pieces of a Laurent polynomial are read by total integral
exponent. -/
def LaurentHomogeneous (d : ℤ) (p : LaurentRing V K) : Prop :=
  ∀ e, (∑ i, e i) ≠ d → p.coeff e = 0

theorem LaurentHomogeneous.mul {r s : ℤ} {p q : LaurentRing V K}
    (hp : LaurentHomogeneous r p) (hq : LaurentHomogeneous s q) :
    LaurentHomogeneous (r+s) (p*q) := by
  intro e he
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro d hd
  apply Finset.sum_eq_zero
  intro f hf
  have hd' : (∑ i, d i) = r := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hd) (hp d h)
  have hf' : (∑ i, f i) = s := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hf) (hq f h)
  have h : d + f ≠ e := by
    intro hh
    apply he
    rw [← hh]
    simp [Pi.add_apply,sum_add_distrib,hd',hf']
  simp [h]

omit [Fintype I] in
theorem LaurentHomogeneous.sum {r : ℤ} {S : Finset I} {p : I → LaurentRing V K}
    (hp : ∀ i ∈ S, LaurentHomogeneous r (p i)) : LaurentHomogeneous r (∑ i ∈ S, p i) := by
  intro e he
  change (AddMonoidAlgebra.coeffAddEquiv (∑ i ∈ S, p i)) e = 0
  rw [map_sum,Finsupp.finsetSum_apply]
  exact sum_eq_zero (fun i hi => hp i hi e he)

theorem laurentMatrix_degree {n : ℕ} {r s : ℤ} (A : Matrix J I (LaurentRing V K))
    (hA : ∀ j i, LaurentHomogeneous r (A j i))
    (f : (Fin n → V) → Laurent V (I → K)) (hf : HasDegree f s) :
    HasDegree (laurentMatrix A ∘ f) (r+s) := by
  intro t e he
  funext j
  rw [← laurentCoordinates_apply_coeff,Function.comp_apply,laurentCoordinates_laurentMatrix]
  apply LaurentHomogeneous.sum (fun i _ => (hA j i).mul ?_) e he
  intro v hv
  simp [hf _ _ hv]

end
end Foulkes.MarkedBinary.AffineCech
