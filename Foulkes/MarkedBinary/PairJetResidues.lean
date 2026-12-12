import Foulkes.MarkedBinary.JetResidues

namespace Foulkes.MarkedBinary.HermiteJets

open Polynomial Finset
open scoped BigOperators Classical
noncomputable section

variable {K I : Type*} [Field K] [Fintype I]

/-- The node polynomial with two specified factors removed. -/
def pairDeletedNodePolynomial (x : I → K) (i j : I) : K[X] :=
  ∏ k ∈ (univ.erase i).erase j, (X-C (x k))

theorem pairDeletedNodePolynomial_comm (x : I → K) (i j : I) :
    pairDeletedNodePolynomial x i j = pairDeletedNodePolynomial x j i := by
  simp only [pairDeletedNodePolynomial,erase_right_comm]

theorem deletedNodePolynomial_factor {x : I → K} {i j : I} (hij : i ≠ j) :
    deletedNodePolynomial x i = (X-C (x j)) * pairDeletedNodePolynomial x i j :=
  (Finset.mul_prod_erase _ (fun k => X-C (x k)) (mem_erase.mpr ⟨hij.symm,mem_univ _⟩)).symm

theorem doublePoleResidue_pairDeleted_left {x : I → K} (hx : Function.Injective x)
    {i j : I} (hij : i ≠ j) :
    doublePoleResidue x ((pairDeletedNodePolynomial x i j)^2) i =
      -(2 : K)/(x i-x j)^3 := by
  let B := deletedNodePolynomial x i
  let H := pairDeletedNodePolynomial x i j
  let z := x i
  let d := x i-x j
  have hd : d ≠ 0 := sub_ne_zero.mpr (fun h => hij (hx h))
  have hfactor : B = (X-C (x j))*H := deletedNodePolynomial_factor hij
  have hB : B.eval z = d * H.eval z := by simp [hfactor,z,d]
  have hH : H.eval z ≠ 0 := by
    intro h
    exact deletedNodePolynomial_eval_ne_zero x hx i (by rw [hB,h,mul_zero])
  have hB' : B.derivative.eval z = H.eval z+d*H.derivative.eval z := by
    simp [hfactor,z,d,derivative_mul]
  have hP : (H^2).eval z = (H.eval z)^2 := by simp
  have hP' : (H^2).derivative.eval z = 2 * H.eval z * H.derivative.eval z := by
    simp [pow_two,derivative_mul,two_mul]
    ring
  change _ / (B.eval z)^2 - _ / (B.eval z)^3 = -(2:K)/d^3
  rw [hB,hB',hP,hP']
  field_simp
  ring

theorem doublePoleResidue_pairDeleted_right {x : I → K} (hx : Function.Injective x)
    {i j : I} (hij : i ≠ j) :
    doublePoleResidue x ((pairDeletedNodePolynomial x i j)^2) j =
      (2 : K)/(x i-x j)^3 := by
  rw [pairDeletedNodePolynomial_comm x i j,doublePoleResidue_pairDeleted_left hx hij.symm]
  rw [show x j-x i = -(x i-x j) by ring,neg_pow]
  norm_num

theorem doublePoleResidue_pairDeleted_other (x : I → K) {i j k : I} (hki : k ≠ i)
    (hkj : k ≠ j) :
    doublePoleResidue x ((pairDeletedNodePolynomial x i j)^2) k = 0 := by
  let H := pairDeletedNodePolynomial x i j
  have hm : k ∈ (univ.erase i).erase j := by simp [hki,hkj]
  have hH : H.eval (x k) = 0 := by
    rw [show H = (X-C (x k))* ∏ l ∈ ((univ.erase i).erase j).erase k, (X-C (x l)) from
      (mul_prod_erase _ _ hm).symm]
    simp
  simp [doublePoleResidue,H,← show H = pairDeletedNodePolynomial x i j from rfl,
    pow_two,derivative_mul,hH]

/-- A sum of weighted Hermite residues recovers each pair difference. -/
theorem sum_weighted_doublePoleResidue_pairDeleted {x : I → K} (hx : Function.Injective x)
    (g : I → K) {i j : I} (hij : i ≠ j) :
    (∑ k, g k * doublePoleResidue x ((pairDeletedNodePolynomial x i j)^2) k) =
      -(2:K)*(g i-g j)/(x i-x j)^3 := by
  have hi : i ∈ (univ : Finset I) := mem_univ i
  have hj : j ∈ (univ : Finset I).erase i := by simp [hij.symm]
  rw [← sum_erase_add _ _ hi, ← sum_erase_add _ _ hj,
    doublePoleResidue_pairDeleted_left hx hij, doublePoleResidue_pairDeleted_right hx hij]
  have hz :
      (∑ k ∈ ((univ : Finset I).erase i).erase j,
        g k * doublePoleResidue x ((pairDeletedNodePolynomial x i j)^2) k) = 0 := by
    apply sum_eq_zero
    intro k hk
    rw [doublePoleResidue_pairDeleted_other _ (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1,
      mul_zero]
  rw [hz,zero_add]
  ring

end
end Foulkes.MarkedBinary.HermiteJets
