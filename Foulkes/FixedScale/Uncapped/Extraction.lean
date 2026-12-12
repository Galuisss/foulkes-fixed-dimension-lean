import Foulkes.FixedScale.Uncapped.Extra

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

namespace Foulkes.FixedScale.Uncapped

open Parts

noncomputable section

/-- The common signed multiplier in the finite capped and uncapped
coefficient descriptions. -/
def shiftedWeyl (t : ℕ) : P (t+1) := radialEuler t*tailEuler t*tailAlternant t

def shiftedPrefix (t : ℕ) {B : ℕ} (hB : 0 < B) (N : ℕ) : P (t+1) :=
  completePrefix N (fun β : NonconstantParts t hB ↦ shiftedLetter β.val)

def shiftedGeom (t : ℕ) {B : ℕ} (hB : 0 < B) (N : ℕ) : P (t+1) :=
  ∏ β : NonconstantParts t hB, geomPrefix N (shiftedLetter β.val)

theorem targetLayers_eq_shiftedPrefix {r : ℕ} (x : Configuration r) (j : ℕ) (hj : j < x.second)
    (hA : 0 < x.a) :
    targetLayers x j = ((shiftedWeyl (r+1)*shiftedPrefix (r+1) hA (j+1)).coeff
      (shiftedReadExponent (j+1) (fun i ↦ x.rows i.succ)) : ℤ) := by
  have hμ : j+1 ≤ ∑ i : Fin (r+2), x.rows i.succ := by
    rw [Fin.sum_univ_succ]
    change j+1 ≤ x.second+∑ i : Fin (r+1), x.rows i.succ.succ
    omega
  rw [targetLayers,← nonsingleton_layers (r+2) x.a (j+1) (by have := x.a_ge_two; omega)]
  unfold Parts.read
  apply congrArg (fun z : ℤ ↦ (z : ℝ))
  change (((∏ i : Fin (r+1+1), (1-X i))*PowerSeries.coeff (j+1) (nonemptyParts (r+1+1) x.a)*
    stripAlternant (weightStaircase (r+1+1))).coeff (stripExponent (youngShifted (fun i ↦ x.rows i.succ)))) = _
  rw [coeff_nonemptyParts_regraded _ hμ,
    completeWeight_of_distinguished_one _ (pureFirstPart (r+1) hA) (shiftedLetter_pureFirstPart _ hA)]
  unfold shiftedWeyl shiftedPrefix
  rw [mul_right_comm (radialEuler (r+1)*tailEuler (r+1))]

private theorem shifted_read_degree {t : ℕ} (μ : Fin (t+1) → ℕ) (n : ℕ) :
    (shiftedReadExponent n μ).degree = ((∑ i, μ i)-n)+(∑ i : Fin t, μ i.succ)+∑ i : Fin t, weightStaircase t i := by
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_succ]
  simp only [shiftedReadExponent,stripExponent_apply,Fin.cons_zero,Fin.cons_succ,
    youngShifted,Finset.sum_add_distrib,add_assoc]

private theorem tailAlternant_minGrade (t : ℕ) :
    MinGrade Finsupp.degree (∑ i : Fin t, weightStaircase t i) (tailAlternant t) := by
  intro e he
  exact ((IsHomogeneous.rename_isHomogeneous_iff (Fin.succ_injective t)).2
    (stripAlternant_isHomogeneous _)).coeff_eq_zero he.ne

/-- The count restriction may be dropped exactly at the expanded
count cap determined by the extracted degree. -/
theorem shiftedPrefix_eq_shiftedGeom_coeff {t B : ℕ} (hB : 0 < B) {N n : ℕ}
    (μ : Fin (t+1) → ℕ) (hN : ((∑ i, μ i)-n)+(∑ i : Fin t, μ i.succ) ≤ N) :
    (shiftedWeyl t*shiftedPrefix t hB N).coeff (shiftedReadExponent n μ) =
      (shiftedWeyl t*shiftedGeom t hB N).coeff (shiftedReadExponent n μ) := by
  have h := completePrefix_agree_geomProduct (fun β : NonconstantParts t hB ↦ shiftedLetter β.val)
    Finsupp.degree N nonconstant_minGrade
  have hE : AgreeThrough Finsupp.degree N (radialEuler t*tailEuler t) (radialEuler t*tailEuler t) :=
    fun _ _ ↦ rfl
  have h' := (hE.mul h).mul_with_minGrade (tailAlternant_minGrade t)
    (show (shiftedReadExponent n μ).degree ≤ N+∑ i : Fin t, weightStaircase t i by
      rw [shifted_read_degree]
      omega)
  change (radialEuler t*tailEuler t*shiftedPrefix t hB N*tailAlternant t).coeff _ = _ at h'
  unfold shiftedWeyl
  simpa only [shiftedGeom,mul_right_comm (radialEuler t*tailEuler t)] using h'

private theorem shiftedGeom_cancel_singletons {t B N n : ℕ} (hB : 2 ≤ B) (hp : 0 < B)
    (μ : Fin (t+1) → ℕ) (hN : ((∑ i, μ i)-n)+(∑ i : Fin t, μ i.succ) ≤ N) :
    (shiftedWeyl t*shiftedGeom t hp N).coeff (shiftedReadExponent n μ) =
      (radialRegrade t (ordinaryPartProduct (t+1) N (B-1))*shiftedTailProduct t N B*
        tailAlternant t).coeff (shiftedReadExponent n μ) := by
  unfold shiftedWeyl shiftedGeom
  rw [geomProduct_split,geomProduct_separate_first (by omega : 1 ≤ B-1),geomProduct_separate_tail (by omega : 1 ≤ B)]
  let C₁ := ∏ i : Fin (t+1), geomPrefix N (radialRegrade t (X i))
  let C₂ := ∏ i : Fin t, geomPrefix N (X i.succ)
  let S := radialRegrade t (ordinaryPartProduct (t+1) N (B-1))*shiftedTailProduct t N B
  let e := shiftedReadExponent n μ
  have hs : AgreeThrough Finsupp.degree N S S := fun _ _ ↦ rfl
  have h := (((radialEuler_cancel t N).mul (tailEuler_cancel t N)).mul hs).mul_with_minGrade
    (tailAlternant_minGrade t) (show e.degree ≤ N+∑ i : Fin t, weightStaircase t i by
      dsimp only [e]
      rw [shifted_read_degree]
      omega)
  simp only [one_mul] at h
  have he : radialEuler t*tailEuler t*tailAlternant t*
      ((C₁*radialRegrade t (ordinaryPartProduct (t+1) N (B-1)))*(C₂*shiftedTailProduct t N B)) =
    (radialEuler t*C₁*(tailEuler t*C₂)*S)*tailAlternant t := by
    unfold S
    ring
  exact (congrArg (fun p : P (t+1) ↦ p.coeff e) he).trans h

/-- The uncapped coefficient can be evaluated with the same shifted
Weyl factor as the capped coefficient. The expanded finite size cutoff
is the total original tail size. -/
theorem uncappedTerm_eq_shiftedGeom {r : ℕ} (x : Configuration r) (j : ℕ)
    (hA : x.a ≤ j) (hj : j < x.second) :
    let hB : 0 < x.tailSize := by
      rw [Configuration.tailSize,Fin.sum_univ_succ]
      change 0 < x.second+x.tail
      omega
    let N := x.tailSize+x.tail
    uncappedTerm x j = ((shiftedWeyl (r+1)*shiftedGeom (r+1) hB N).coeff
      (shiftedReadExponent (j+1) (fun i ↦ x.rows i.succ)) : ℤ) := by
  intro hB N
  let t := r+1
  let μ : Fin (t+1) → ℕ := fun i ↦ x.rows i.succ
  let B := x.tailSize
  let D := B-(j+1)
  have h₂ : 2 ≤ B := by
    have hs : x.tailSize = x.second+x.tail := by
      rw [Configuration.tailSize,Fin.sum_univ_succ,Configuration.tail]
    change 2 ≤ x.tailSize
    have := x.a_ge_two
    omega
  have hDB : D ≤ B-1 := by unfold D; omega
  have hDN : D ≤ N := by unfold D B N; omega
  have hD₁ : D ≤ B := by unfold D; omega
  have hN : ((∑ i, μ i)-(j+1))+(∑ i : Fin t, μ i.succ) ≤ N := by
    change D+x.tail ≤ N
    unfold D B N
    omega
  rw [shiftedGeom_cancel_singletons h₂ hB μ hN]
  unfold uncappedTerm
  apply congrArg (fun z : ℤ ↦ (z : ℝ))
  have hQ : AgreeThrough (radialGrade t) D (radialRegrade t (E (t+1) B))
      (radialRegrade t (ordinaryPartProduct (t+1) N (B-1))) :=
    (((radialRegrade_E_agree_ordinaryPartProduct t B).mono hD₁).trans
      (ordinaryPartProduct_truncate_radial t D B B hD₁)).trans
      ((ordinaryPartProduct_truncate_radial t D N (B-1) hDB).trans
        (ordinaryPartProduct_change_count t D D N B hDN hD₁)).symm
  have hR : AgreeThrough (radialGrade t) D (completePrefix B (shiftedTailAlphabet t B))
      (shiftedTailProduct t N B) := by
    apply ((shiftedTail_completePrefix_agree t B B).mono hD₁).trans
    unfold shiftedTailProduct
    apply AgreeThrough.prod
    intro β _
    have he : MinGrade (radialGrade t) 1 (shiftedTailPart β.val) := by
      apply (MinGrade.monomial (radialGrade t) _ (1 : ℤ)).of_le
      have h := β.property.1
      change 1 ≤ β.val.degree-1
      omega
    exact ((geomPrefix_agree_count _ he le_rfl hD₁).symm).trans (geomPrefix_agree_count _ he le_rfl hDN)
  exact ((hQ.mul hR).mul (show AgreeThrough (radialGrade t) D (tailAlternant t) (tailAlternant t) from fun _ _ ↦ rfl))
    (show radialGrade t (shiftedReadExponent (j+1) μ) ≤ D from le_rfl)

end
end Foulkes.FixedScale.Uncapped
