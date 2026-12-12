import Foulkes.FixedScale.BinaryHookSpecialization

open Foulkes.Finite MvPolynomial
open scoped BigOperators

namespace Foulkes.FixedScale

theorem binaryTailCauchyCoefficient_snoc_zero {r s v : ℕ} (l : Fin s → ℕ) :
    binaryTailCauchyCoefficient (r := r) (v := v) (Fin.snoc (fun i ↦ l i+1) 0) =
      binaryTailCauchyCoefficient (r := r) (v := v) l := by
  apply MvPolynomial.funext
  intro y
  rw [eval_binaryTailCauchyCoefficient, eval_binaryTailCauchyCoefficient,
    rectangularCauchyCoefficient_snoc_zero]

theorem binaryShiftedPartition_snoc_zero {s : ℕ} (rows : Fin s → ℕ) :
    binaryShiftedPartition (Fin.snoc rows 0) =
      Fin.snoc (fun i ↦ binaryShiftedPartition rows i+1) 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [binaryShiftedPartition, weightStaircase]
  · simp only [binaryShiftedPartition, Fin.snoc_castSucc, weightStaircase, Fin.val_castSucc]
    have := j.isLt
    omega

def binaryPadPartition {s : ℕ} (rows : Fin s → ℕ) : (extra : ℕ) → Fin (s+extra) → ℕ
  | 0 => rows
  | extra+1 => Fin.snoc (binaryPadPartition rows extra) 0

theorem binaryTailCauchyCoefficient_padding {r s v : ℕ} (rows : Fin s → ℕ) (extra : ℕ) :
    binaryTailCauchyCoefficient (r := r) (v := v)
      (binaryShiftedPartition (binaryPadPartition rows extra)) =
    binaryTailCauchyCoefficient (r := r) (v := v) (binaryShiftedPartition rows) := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
    rw [binaryPadPartition, binaryShiftedPartition_snoc_zero,
      binaryTailCauchyCoefficient_snoc_zero, ih]

private theorem antitone_snoc_zero {s : ℕ} {rows : Fin s → ℕ} (hrows : Antitone rows) :
    Antitone (Fin.snoc rows 0) := by
  intro i j hij
  revert hij
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · intro _
    rw [Fin.snoc_last]
    exact Nat.zero_le _
  · refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · intro hij
      have h := j.isLt
      change s ≤ j.val at hij
      omega
    · intro hij
      simp only [Fin.snoc_castSucc]
      exact hrows (show i ≤ j from hij)

theorem binaryPadPartition_antitone {s : ℕ} {rows : Fin s → ℕ} (hrows : Antitone rows)
    (extra : ℕ) : Antitone (binaryPadPartition rows extra) := by
  induction extra with
  | zero => exact hrows
  | succ extra ih => exact antitone_snoc_zero ih

theorem binaryPadPartition_sum {s : ℕ} (rows : Fin s → ℕ) (extra : ℕ) :
    (∑ i, binaryPadPartition rows extra i) = ∑ i, rows i := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
    change (∑ i : Fin (s+extra+1), Fin.snoc (binaryPadPartition rows extra) 0 i) = _
    rw [Fin.sum_univ_castSucc
      (Fin.snoc (binaryPadPartition rows extra) 0 : Fin (s+extra+1) → ℕ)]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, add_zero]
    exact ih

theorem binaryPadPartition_apply {s : ℕ} (rows : Fin s → ℕ) (extra : ℕ)
    (i : Fin (s+extra)) :
    binaryPadPartition rows extra i = if h : i.val < s then rows ⟨i.val,h⟩ else 0 := by
  induction extra with
  | zero =>
    have hi : i.val < s := i.isLt
    simp only [binaryPadPartition, dite_eq_left hi, Fin.eta]
  | succ extra ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [binaryPadPartition, show ¬s+extra < s by omega]
    · simpa only [binaryPadPartition, Fin.snoc_castSucc, Fin.val_castSucc] using ih j

/-- A partition of degree n has zero rows after row n. -/
theorem binaryPartition_row_eq_zero_of_size {s n : ℕ} {rows : Fin s → ℕ} (hrows : Antitone rows)
    (hsize : ∑ i, rows i = n) (i : Fin s) (hi : n ≤ i.val) :
    rows i = 0 := by
  by_contra! h
  have hpos : 1 ≤ rows i := Nat.pos_of_ne_zero h
  have hs : (∑ j ∈ Finset.Iic i, (1 : ℕ)) ≤ ∑ j ∈ Finset.Iic i, rows j :=
    Finset.sum_le_sum fun j hj ↦ hpos.trans (hrows (Finset.mem_Iic.mp hj))
  have ht := hs.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _))
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Fin.card_Iic, hsize] at ht
  change i.val+1 ≤ n at ht
  omega

theorem binaryHookLeg_snoc_zero {s : ℕ} (rows : Fin s → ℕ) (i : Fin s) (c : ℕ) :
    binaryHookLeg (Fin.snoc rows 0) i.castSucc c = binaryHookLeg rows i c := by
  unfold binaryHookLeg
  have he : ((Finset.Ioi i).filter (fun j ↦ c < rows j)).image Fin.castSucc =
      (Finset.Ioi i.castSucc).filter (fun j ↦ c < (Fin.snoc rows 0 : Fin (s+1) → ℕ) j) := by
    ext j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · constructor
      · intro h
        obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h
        exact False.elim (Fin.castSucc_ne_last k hk)
      · simp
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ioi, Fin.snoc_castSucc,
        Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
      exact ⟨fun ⟨j,hj,he⟩ ↦ he ▸ hj, fun h ↦ ⟨k,h,rfl⟩⟩
  rw [← he]
  exact Finset.card_image_iff.mpr fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h

theorem binaryHookLength_snoc_zero {s : ℕ} (rows : Fin s → ℕ) (i : Fin s) (c : ℕ) :
    binaryHookLength (Fin.snoc rows 0) i.castSucc c = binaryHookLength rows i c := by
  simp only [binaryHookLength, Fin.snoc_castSucc, binaryHookLeg_snoc_zero]

end Foulkes.FixedScale
