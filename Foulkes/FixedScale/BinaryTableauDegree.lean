import Foulkes.FixedScale.BinaryTableauRows
import Foulkes.TauCeti.Combinatorics.Young.HookLength.Formula
import Foulkes.Finite.YoungDegree

open scoped BigOperators

namespace Foulkes.FixedScale

open Foulkes.Finite OAI.Problem346.FiniteCharacter

private theorem youngDescendingVandermonde_real_product {K : ℕ} (l : Fin K → ℕ) (hl : StrictAnti l) :
    youngDescendingVandermonde K (fun i ↦ (l i : ℝ)) =
      ∏ i : Fin K, ∏ j ∈ Finset.Ioi i, ((l i : ℝ)-(l j : ℝ)) := by
  have hPos := youngDescendingVandermonde_pos K l hl
  rw [← abs_of_pos hPos,youngDescendingVandermonde_eq_sign_mul,abs_mul]
  have hsign : |((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin K)) : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin K))) with h | h <;> simp [h]
  rw [hsign,one_mul,youngVandermonde_eq_det,Matrix.det_vandermonde,Finset.abs_prod]
  simp_rw [Finset.abs_prod]
  refine Finset.prod_congr rfl (fun i _ ↦ Finset.prod_congr rfl (fun j hj ↦ ?_))
  have hi : (l j : ℝ) < l i := by exact_mod_cast hl (Finset.mem_Ioi.mp hj)
  rw [abs_of_neg (sub_neg.mpr hi),neg_sub]

/-- The actual Jacobi--Trudi irreducible degree equals the standard
Young tableau count of the same finite-row shape. -/
theorem binaryJacobiTrudi_degree_eq_standardCount (I : Type) [Fintype I] {K : ℕ}
    (rows : Fin K → ℕ) (hr : Antitone rows) (hsize : (∑ i, rows i) = Fintype.card I) :
    (jacobiTrudiYoungCharacter I rows 1).re = (binaryStandardCount ⟨rows,hr⟩ : ℝ) := by
  let μ := binaryDiagramOfRows rows hr
  let l := youngShifted rows
  let P : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun i j ↦ youngReciprocalFactorial (l i) (weightStaircase K j)
  let H := ∏ i : Fin K, ((l i).factorial : ℝ)
  let V := youngDescendingVandermonde K (fun i ↦ (l i : ℝ))
  have hl : StrictAnti l := youngShifted_strictAnti rows hr
  have hH : 0 < H := by unfold H; positivity
  have hdet : H*P.det = V := by
    have he : Matrix.diagonal (fun i ↦ ((l i).factorial : ℝ))*P =
        (Matrix.of fun i j : Fin K ↦ (l i).descFactorial (weightStaircase K j) :
          Matrix (Fin K) (Fin K) ℕ).map (Nat.castRingHom ℝ) := by
      ext i j
      simp [P,Matrix.diagonal_mul,youngReciprocalFactorial_mul_factorial]
    have h := youngDescFactorial_det K l
    rw [← he,Matrix.det_mul,Matrix.det_diagonal] at h
    exact h
  have hμ : μ.colLen 0 ≤ K := colLen_zero_binaryDiagramOfRows_le hr
  have hβ (i : Fin K) : μ.betaNumber K i.val = l i := by
    rw [_root_.YoungDiagram.betaNumber_def,show μ.rowLen i = rows i from rowLen_binaryDiagramOfRows hr i]
    rfl
  have hEqH : (∏ i ∈ Finset.range K, ((μ.betaNumber K i).factorial : ℝ)) = H := by
    rw [← Fin.prod_univ_eq_prod_range (fun i ↦ ((μ.betaNumber K i).factorial : ℝ))]
    unfold H
    exact Finset.prod_congr rfl (fun i _ ↦ by rw [hβ])
  have hEqV : (∏ k ∈ Finset.range K, ∏ j ∈ Finset.Ico (k+1) K,
      ((μ.betaNumber K k : ℝ)-μ.betaNumber K j)) = V := by
    rw [← Fin.prod_univ_eq_prod_range (fun k ↦ ∏ j ∈ Finset.Ico (k+1) K,
      ((μ.betaNumber K k : ℝ)-μ.betaNumber K j))]
    unfold V
    rw [youngDescendingVandermonde_real_product l hl]
    refine Finset.prod_congr rfl (fun i _ ↦ ?_)
    simp only [← hβ]
    have he := Finset.prod_map (Finset.Ioi i) Fin.valEmbedding (fun j : ℕ ↦
      (μ.betaNumber K i.val : ℝ)-μ.betaNumber K j)
    rw [Fin.map_valEmbedding_Ioi,← Finset.Ico_add_one_left_eq_Ioo] at he
    exact he
  have hV : ((∏ k ∈ Finset.range K, ∏ j ∈ Finset.Ico (k+1) K,
      (μ.betaNumber K k-μ.betaNumber K j) : ℕ) : ℝ) = V := by
    push_cast
    refine (Finset.prod_congr rfl (fun i _ ↦ Finset.prod_congr rfl (fun j hj ↦ ?_))).trans hEqV
    have hJ := Finset.mem_Ico.mp hj
    exact Nat.cast_sub ((_root_.YoungDiagram.betaNumber_lt_betaNumber μ
      (show i < j by omega) hJ.2).le)
  have hT := TauCeti.standardCount_mul_prod_factorial_betaNumber μ hμ
  have hTc : ((TauCeti.standardCount μ : ℕ) : ℝ)*(∏ i ∈ Finset.range K, ((μ.betaNumber K i).factorial : ℝ)) =
      (μ.card.factorial : ℝ)*((∏ k ∈ Finset.range K, ∏ j ∈ Finset.Ico (k+1) K,
      (μ.betaNumber K k-μ.betaNumber K j) : ℕ) : ℝ) := by exact_mod_cast hT
  rw [hEqH,hV,show μ.card = Fintype.card I from (card_binaryDiagramOfRows hr).trans hsize] at hTc
  rw [jacobiTrudiYoungCharacter_degree_eq_det I K rows hsize]
  change ((Fintype.card I).factorial : ℝ)*P.det = (TauCeti.standardCount μ : ℝ)
  apply (mul_left_inj' hH.ne').1
  nlinarith only [hTc,congrArg (fun v : ℝ ↦ ((Fintype.card I).factorial : ℝ)*v) hdet]

end Foulkes.FixedScale
