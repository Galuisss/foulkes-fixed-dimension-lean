import Foulkes.MarkedBinary.HermiteJets
import Foulkes.MarkedBinary.WronskianLinear

namespace Foulkes.MarkedBinary.HermiteJets

open Polynomial Finset
open scoped BigOperators Classical
noncomputable section

variable {K ι : Type*} [Field K] [Fintype ι]

def nodePolynomial (x : ι → K) : K[X] := ∏ i, (X-C (x i))

def deletedNodePolynomial (x : ι → K) (i : ι) : K[X] :=
  ∏ j ∈ univ.erase i, (X-C (x j))

theorem nodePolynomial_factor (x : ι → K) (i : ι) :
    nodePolynomial x = (X-C (x i)) * deletedNodePolynomial x i :=
  (Finset.mul_prod_erase univ (fun j => X-C (x j)) (mem_univ i)).symm

theorem deletedNodePolynomial_eval_ne_zero (x : ι → K) (hx : Function.Injective x) (i : ι) :
    (deletedNodePolynomial x i).eval (x i) ≠ 0 := by
  rw [deletedNodePolynomial, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  simp [sub_ne_zero.mpr (fun h => (mem_erase.mp hj).1 (hx h.symm))]

theorem lagrangeBasis_eq_deleted (x : ι → K) (i : ι) :
    Lagrange.basis univ x i =
      C (((deletedNodePolynomial x i).eval (x i))⁻¹) * deletedNodePolynomial x i := by
  simp only [Lagrange.basis,Lagrange.basisDivisor,deletedNodePolynomial,eval_prod,
    eval_sub,eval_X,eval_C,Finset.prod_mul_distrib,← map_prod,Finset.prod_inv_distrib]

/-- The simple-pole coefficient of P divided by the square of the node
polynomial at a specified node. -/
def doublePoleResidue (x : ι → K) (P : K[X]) (i : ι) : K :=
  let B := deletedNodePolynomial x i
  (P.derivative.eval (x i)) / (B.eval (x i))^2 -
    (2 * P.eval (x i) * B.derivative.eval (x i)) / (B.eval (x i))^3

private theorem lagrangeBasis_degree (x : ι → K) (hx : Function.Injective x) (i : ι) :
    (Lagrange.basis univ x i).natDegree = Fintype.card ι-1 := by
  simpa using Lagrange.natDegree_basis hx.injOn (mem_univ i)

private theorem derivativeBasis_natDegree (x : ι → K) (hx : Function.Injective x) (i : ι) :
    (derivativeBasis x i).natDegree = 2*Fintype.card ι-1 := by
  have hb := lagrangeBasis_degree x hx i
  have hp : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [derivativeBasis,natDegree_mul (X_sub_C_ne_zero _) (pow_ne_zero _ (Lagrange.basis_ne_zero hx.injOn (mem_univ i))),
    natDegree_X_sub_C,natDegree_pow,hb]
  omega

private theorem derivativeBasis_coeff_top (x : ι → K) (hx : Function.Injective x) (i : ι) :
    (derivativeBasis x i).coeff (2*Fintype.card ι-1) =
      ((deletedNodePolynomial x i).eval (x i))⁻¹ ^ 2 := by
  rw [← derivativeBasis_natDegree x hx i, ← leadingCoeff, derivativeBasis,leadingCoeff_mul,
    leadingCoeff_X_sub_C,one_mul,leadingCoeff_pow,lagrangeBasis_eq_deleted,
    leadingCoeff_mul,leadingCoeff_C]
  have hmonic : (deletedNodePolynomial x i).Monic := by
    unfold deletedNodePolynomial
    exact monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C (x j))
  rw [hmonic, mul_one]

private theorem interpolate_top_coeff (x : ι → K) (hx : Function.Injective x) (P : K[X]) :
    (interpolate x (fun i => P.eval (x i)) (fun i => P.derivative.eval (x i))).coeff
      (2*Fintype.card ι-1) = ∑ i, doublePoleResidue x P i := by
  rw [interpolate,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  let B := deletedNodePolynomial x i
  let L := Lagrange.basis univ x i
  let z := x i
  have he : C (P.eval z) * valueBasis x i + C (P.derivative.eval z) * derivativeBasis x i =
      C (P.eval z) * L^2 + C (P.derivative.eval z-2*P.eval z*L.derivative.eval z) * derivativeBasis x i := by
    simp only [valueBasis,derivativeBasis,L,z,map_sub,map_mul,map_ofNat]
    ring
  have hb := lagrangeBasis_degree x hx i
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hz : (L^2).coeff (2*Fintype.card ι-1) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_pow]
    rw [show L.natDegree=Fintype.card ι-1 from hb]
    omega
  rw [he,coeff_add,coeff_C_mul,coeff_C_mul,hz,mul_zero,zero_add,derivativeBasis_coeff_top x hx]
  have hL : L.derivative.eval z = (B.eval z)⁻¹ * B.derivative.eval z := by
    simp [L,lagrangeBasis_eq_deleted,derivative_mul,B,z]
  rw [hL]
  change _ = P.derivative.eval z / (B.eval z)^2 - (2*P.eval z*B.derivative.eval z) / (B.eval z)^3
  have hn : B.eval z ≠ 0 := deletedNodePolynomial_eval_ne_zero x hx i
  change ((P.derivative.eval z - 2 * P.eval z * ((B.eval z)⁻¹ * B.derivative.eval z)) * (B.eval z)⁻¹ ^ 2) = _
  field_simp

/-- The double-pole residues sum to zero below the simple-pole degree at
infinity. This follows by taking the top coefficient in Hermite interpolation. -/
theorem sum_doublePoleResidue_eq_zero [Nonempty ι] (x : ι → K) (hx : Function.Injective x) (P : K[X])
    (hP : P.natDegree < 2*Fintype.card ι-1) : (∑ i, doublePoleResidue x P i) = 0 := by
  rw [← interpolate_top_coeff x hx P, ← eq_interpolate x hx P (by omega)]
  exact coeff_eq_zero_of_natDegree_lt hP

/-- The Wronskian admits an exact rational primitive and so has zero obstruction
at every double-pole residue. -/
theorem doublePoleResidue_wronskian (x : ι → K) (hx : Function.Injective x) (C₀ : K[X]) (i : ι) :
    doublePoleResidue x (polynomialWronskian (nodePolynomial x) C₀) i = 0 := by
  let B := deletedNodePolynomial x i
  let z := x i
  have hA : nodePolynomial x = (X-C z)*B := nodePolynomial_factor x i
  have he : (nodePolynomial x).eval z = 0 := by simp [hA]
  have hD : (nodePolynomial x).derivative.eval z = B.eval z := by simp [hA,derivative_mul]
  have hD2 : (nodePolynomial x).derivative.derivative.eval z = 2*B.derivative.eval z := by
    simp [hA,derivative_mul,two_mul]
  let P := polynomialWronskian (nodePolynomial x) C₀
  have hp : P.eval z = -B.eval z * C₀.eval z := by
    simp [P,polynomialWronskian,he,hD]
  have hpd : P.derivative.eval z = -(2*B.derivative.eval z)*C₀.eval z := by
    simp [P,polynomialWronskian,derivative_mul,he,hD,hD2]
  change P.derivative.eval z / (B.eval z)^2 - (2*P.eval z*B.derivative.eval z)/(B.eval z)^3 = 0
  rw [hp,hpd]
  have hn : B.eval z ≠ 0 := deletedNodePolynomial_eval_ne_zero x hx i
  field_simp
  ring

end
end Foulkes.MarkedBinary.HermiteJets
