import Foulkes.MarkedBinary.PairMarkerEquation

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

/-- The alternating bracket in the ordered basis of the binary letters. -/
def binaryBracket (x y : Fin 2 → ℂ) : ℂ := x 0 * y 1 - x 1 * y 0

private theorem binaryBracket_self (v : Fin 2 → ℂ) : binaryBracket v v = 0 := by
  simp [binaryBracket,mul_comm]

private theorem binaryBracket_flip (v w : Fin 2 → ℂ) :
    binaryBracket v w = -binaryBracket w v := by
  unfold binaryBracket
  ring

theorem binaryBracket_three (u v w : Fin 2 → ℂ) :
    binaryBracket u v • binaryLinear w + binaryBracket v w • binaryLinear u +
      binaryBracket w u • binaryLinear v = 0 := by
  simp only [binaryBracket,binaryLinear,Fin.sum_univ_two,← C_mul',map_sub,map_mul]
  ring

def deleteTwo {b : ℕ} (x : Fin b → Fin 2 → ℂ) (i j : Fin b) : Binary :=
  ∏ t ∈ ((univ : Finset (Fin b)).erase i).erase j, binaryLinear (x t)

/-- The pair entries in the Wronskian reduction are the bracket times the
joint-marker form on the product with the two distinguished factors deleted. -/
def pairMarkerEntry {b : ℕ} (F : Equation 2) (x : Fin b → Fin 2 → ℂ) (i j : Fin b) : ℂ :=
  binaryBracket (x i) (x j) *
    jointMarkerForm F (∏ t, binaryLinear (x t)) (deleteTwo x i j)

private theorem pairMarkerEntry_diag {b : ℕ} (F : Equation 2) (x : Fin b → Fin 2 → ℂ)
    (i : Fin b) : pairMarkerEntry F x i i = 0 := by
  simp [pairMarkerEntry,binaryBracket_self]

private theorem pairMarkerEntry_flip {b : ℕ} (F : Equation 2) (x : Fin b → Fin 2 → ℂ)
    (i j : Fin b) : pairMarkerEntry F x i j = -pairMarkerEntry F x j i := by
  have he : ((univ : Finset (Fin b)).erase i).erase j = (univ.erase j).erase i := by
    ext t
    simp only [mem_erase,mem_univ,and_true]
    tauto
  unfold pairMarkerEntry deleteTwo
  nth_rw 1 [he,binaryBracket_flip]
  rw [neg_mul]

/-- The three-term bracket identity survives evaluation by the joint-marker
form at a fixed split binary form. -/
theorem pairMarkerEntry_cyclic {b : ℕ} (F : Equation 2) (x : Fin b → Fin 2 → ℂ)
    (i j k : Fin b) : pairMarkerEntry F x i j + pairMarkerEntry F x j k + pairMarkerEntry F x k i = 0 := by
  by_cases hij : i=j
  · subst j
    rw [pairMarkerEntry_diag,zero_add,pairMarkerEntry_flip F x k i,add_neg_cancel]
  by_cases hjk : j=k
  · subst k
    rw [pairMarkerEntry_diag,add_zero,pairMarkerEntry_flip F x j i,add_neg_cancel]
  by_cases hki : k=i
  · subst k
    rw [pairMarkerEntry_diag,add_zero,pairMarkerEntry_flip F x j i,add_neg_cancel]
  let R := (((univ : Finset (Fin b)).erase i).erase j).erase k
  let P : Binary := ∏ t ∈ R, binaryLinear (x t)
  have hR₁ : (((univ : Finset (Fin b)).erase j).erase k).erase i = R := by
    ext t
    simp only [R,mem_erase,mem_univ,and_true]
    tauto
  have hR₂ : (((univ : Finset (Fin b)).erase k).erase i).erase j = R := by
    ext t
    simp only [R,mem_erase,mem_univ,and_true]
    tauto
  have hdel₁ : deleteTwo x i j = binaryLinear (x k) * P :=
    (Finset.mul_prod_erase _ _ (by simp [Ne.symm hjk,hki])).symm
  have hdel₂ : deleteTwo x j k = binaryLinear (x i) * P := by
    dsimp only [deleteTwo,P]
    rw [← hR₁]
    exact (Finset.mul_prod_erase ((univ.erase j).erase k) (fun t => binaryLinear (x t))
      (a:=i) (by simp [hij,Ne.symm hki])).symm
  have hdel₃ : deleteTwo x k i = binaryLinear (x j) * P := by
    dsimp only [deleteTwo,P]
    rw [← hR₂]
    exact (Finset.mul_prod_erase ((univ.erase k).erase i) (fun t => binaryLinear (x t))
      (a:=j) (by simp [Ne.symm hij,hjk])).symm
  unfold pairMarkerEntry
  rw [hdel₁,hdel₂,hdel₃, ← jointMarkerForm_smul, ← jointMarkerForm_smul, ← jointMarkerForm_smul,
    ← jointMarkerForm_add, ← jointMarkerForm_add]
  rw [← smul_mul_assoc,← smul_mul_assoc,← smul_mul_assoc, ← add_mul, ← add_mul,
    binaryBracket_three,zero_mul,jointMarkerForm_zero]

/-- The pair entries are differences of their row-average potentials. -/
theorem pairMarkerEntry_potential {b : ℕ} (F : Equation 2) (x : Fin b → Fin 2 → ℂ)
    (i j : Fin b) :
    pairMarkerEntry F x i j =
      ((b:ℂ)⁻¹ * ∑ k, pairMarkerEntry F x i k) - ((b:ℂ)⁻¹ * ∑ k, pairMarkerEntry F x j k) := by
  have hb : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  have h (k : Fin b) : pairMarkerEntry F x i k - pairMarkerEntry F x j k = pairMarkerEntry F x i j := by
    have hc := pairMarkerEntry_cyclic F x i j k
    rw [pairMarkerEntry_flip F x k i] at hc
    linear_combination -hc
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,inv_mul_cancel₀ hb,one_mul]

/-- The repeated-factor identity annihilates the coefficient after setting
the two omitted binary factors equal. -/
theorem pairMarkerForm_deleted_zero_of_repeat {b : ℕ} (hb : 2 < b) (F : Equation 2)
    (marked : ∀ h, F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1)
    (split : aeval (formalCoefficients b 2) F = 0)
    (x : Fin b → Fin 2 → ℂ) (i j : Fin b) (hij : i≠j) (he : x i=x j) :
    jointMarkerForm F (∏ k, binaryLinear (x k)) (deleteTwo x i j) = 0 := by
  have hD : (deleteTwo x i j).IsHomogeneous (b-2) := by
    have hh := IsHomogeneous.prod ((univ.erase i).erase j) (fun k => binaryLinear (x k))
      (fun _ => 1) (fun k _ => binaryLinear_homogeneous (x k))
    simpa [deleteTwo, card_erase_of_mem (mem_erase.mpr ⟨hij.symm,mem_univ j⟩),card_erase_of_mem (mem_univ i),
      Nat.sub_sub] using hh
  have ha : (∏ k, binaryLinear (x k)) = (binaryLinear (x i))^2 * deleteTwo x i j := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← Finset.mul_prod_erase (univ.erase i) _ (a:=j) (mem_erase.mpr ⟨hij.symm,mem_univ j⟩),
      ← he, ← mul_assoc, ← pow_two]
    rfl
  rw [ha]
  exact jointMarkerForm_repeated_factor_zero hb F marked split (x i) _ hD

end
end Foulkes.MarkedBinary
