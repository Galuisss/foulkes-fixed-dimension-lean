import Foulkes.FixedScale.BinarySchurMajorant
import Foulkes.FixedScale.BinaryInnerArc

open Foulkes.Finite
open scoped BigOperators

namespace Foulkes.FixedScale

def binaryShiftedPartition {s : ℕ} (rows : Fin s → ℕ) (i : Fin s) : ℕ :=
  rows i + weightStaircase s i

theorem binaryShiftedPartition_strictAnti {s : ℕ} {rows : Fin s → ℕ} (hrows : Antitone rows) :
    StrictAnti (binaryShiftedPartition rows) := fun _ _ hij ↦
  Nat.add_lt_add_of_le_of_lt (hrows hij.le) (weightStaircase_strictAnti s hij)

def binaryUnshiftPartition {s : ℕ} (l : Fin s → ℕ) (i : Fin s) : ℕ :=
  l i-weightStaircase s i

private theorem strictAnti_fin_gap {s : ℕ} {l : Fin s → ℕ} (hl : StrictAnti l)
    {i j : Fin s} (hij : i ≤ j) : j.val-i.val ≤ l i-l j := by
  have hsub : (Finset.Icc i j).image l ⊆ Finset.Icc (l j) (l i) := by
    intro a ha
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hik,hkj⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨hl.antitone hkj, hl.antitone hik⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_iff.mpr hl.injective.injOn, Fin.card_Icc, Nat.card_Icc] at hc
  have hij' : i.val ≤ j.val := hij
  have h := hl.antitone hij
  omega

theorem strictAnti_ge_weightStaircase {s : ℕ} {l : Fin s → ℕ} (hl : StrictAnti l) (i : Fin s) :
    weightStaircase s i ≤ l i := by
  cases s with
  | zero => exact Fin.elim0 i
  | succ s =>
    have h := strictAnti_fin_gap hl (Fin.le_last i)
    simp only [Fin.val_last] at h
    unfold weightStaircase
    omega

theorem binaryShiftedPartition_unshift {s : ℕ} {l : Fin s → ℕ} (hl : StrictAnti l) :
    binaryShiftedPartition (binaryUnshiftPartition l) = l := by
  funext i
  unfold binaryShiftedPartition binaryUnshiftPartition
  exact Nat.sub_add_cancel (strictAnti_ge_weightStaircase hl i)

theorem binaryUnshiftPartition_antitone {s : ℕ} {l : Fin s → ℕ} (hl : StrictAnti l) :
    Antitone (binaryUnshiftPartition l) := by
  intro i j hij
  have hg := strictAnti_fin_gap hl hij
  have hi := strictAnti_ge_weightStaircase hl i
  have hj := strictAnti_ge_weightStaircase hl j
  have hij' : i.val ≤ j.val := hij
  have hi' := i.isLt
  have hj' := j.isLt
  have h := hl.antitone hij
  unfold binaryUnshiftPartition weightStaircase at *
  omega

theorem binaryUnshiftPartition_sum {s n : ℕ} {l : Fin s → ℕ}
    (hl : l ∈ StrictExponents s (n+∑ i, weightStaircase s i)) :
    (∑ i, binaryUnshiftPartition l i) = n := by
  have hs := Finset.mem_filter.mp hl
  have hsum := (Finset.mem_piAntidiag.mp hs.1).1
  have ht (i : Fin s) := Nat.sub_add_cancel (strictAnti_ge_weightStaircase hs.2 i)
  have h : (∑ i, (binaryUnshiftPartition l i + weightStaircase s i)) = ∑ i, l i :=
    Finset.sum_congr rfl (fun i _ ↦ ht i)
  rw [Finset.sum_add_distrib, hsum] at h
  omega

def binaryHookLeg {s : ℕ} (rows : Fin s → ℕ) (i : Fin s) (c : ℕ) : ℕ :=
  ((Finset.Ioi i).filter (fun j ↦ c < rows j)).card

def binaryHookLength {s : ℕ} (rows : Fin s → ℕ) (i : Fin s) (c : ℕ) : ℕ :=
  rows i-c+binaryHookLeg rows i c

def binaryHookGap {s : ℕ} (rows : Fin s → ℕ) (i j : Fin s) : ℕ :=
  binaryShiftedPartition rows i - binaryShiftedPartition rows j

theorem binaryHookLength_pos {s : ℕ} {rows : Fin s → ℕ} {i : Fin s} {c : ℕ}
    (hc : c < rows i) : 0 < binaryHookLength rows i c := by
  unfold binaryHookLength
  omega

private theorem card_Fin_Ioi {s : ℕ} (i : Fin s) :
    (Finset.Ioi i).card = weightStaircase s i := by
  cases s with
  | zero => exact Fin.elim0 i
  | succ s =>
    rw [show Finset.Ioi i = Finset.Ioc i (Fin.last s) by ext j; simp [Fin.le_last]]
    rw [Fin.card_Ioc]
    simp [weightStaircase]

private theorem binaryHookLength_le_shifted {s : ℕ} (rows : Fin s → ℕ) (i : Fin s) (c : ℕ) :
    binaryHookLength rows i c ≤ binaryShiftedPartition rows i := by
  have h : binaryHookLeg rows i c ≤ weightStaircase s i := by
    rw [← card_Fin_Ioi]
    exact Finset.card_filter_le _ _
  unfold binaryHookLength binaryShiftedPartition
  omega

private theorem binaryHookLength_injOn {s : ℕ} (rows : Fin s → ℕ) (i : Fin s) :
    Set.InjOn (binaryHookLength rows i) (Finset.range (rows i)) := by
  have hLeg : Antitone (binaryHookLeg rows i) := by
    intro a b hab
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hji,hjb⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hji,hab.trans_lt hjb⟩
  have hHook : StrictAntiOn (binaryHookLength rows i) (Finset.range (rows i)) := by
    intro a ha b hb hab
    have hb' : b < rows i := Finset.mem_range.mp hb
    have hh := hLeg hab.le
    unfold binaryHookLength
    omega
  exact hHook.injOn

private theorem binaryHookGap_injOn {s : ℕ} {rows : Fin s → ℕ} (hrows : Antitone rows) (i : Fin s) :
    Set.InjOn (binaryHookGap rows i) (Finset.Ioi i) := by
  intro a ha b hb hab
  have h := binaryShiftedPartition_strictAnti hrows
  have ha' := h (Finset.mem_Ioi.mp ha)
  have hb' := h (Finset.mem_Ioi.mp hb)
  apply h.injective
  unfold binaryHookGap at hab
  omega

private theorem binaryHookLength_ne_gap {s : ℕ} {rows : Fin s → ℕ} (hrows : Antitone rows)
    {i j : Fin s} (hij : i < j) {c : ℕ} (hc : c < rows i) :
    binaryHookLength rows i c ≠ binaryHookGap rows i j := by
  have hGap : binaryHookGap rows i j = rows i-rows j + (j.val-i.val) := by
    have hl := hrows hij.le
    have hi := i.isLt
    have hj := j.isLt
    have hij' : i.val < j.val := hij
    unfold binaryHookGap binaryShiftedPartition weightStaircase
    omega
  rw [hGap]
  by_cases hcj : c < rows j
  · have hs : Finset.Ioc i j ⊆ (Finset.Ioi i).filter (fun k ↦ c < rows k) := by
      intro k hk
      obtain ⟨hki,hkj⟩ := Finset.mem_Ioc.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioi.mpr hki, hcj.trans_le (hrows hkj)⟩
    have hcard : j.val-i.val ≤ binaryHookLeg rows i c := by
      rw [← Fin.card_Ioc]
      exact Finset.card_le_card hs
    unfold binaryHookLength
    omega
  · have hs : (Finset.Ioi i).filter (fun k ↦ c < rows k) ⊆ Finset.Ioo i j := by
      intro k hk
      obtain ⟨hki,hkc⟩ := Finset.mem_filter.mp hk
      have hkj : k < j := by
        by_contra! h
        exact hcj (hkc.trans_le (hrows h))
      exact Finset.mem_Ioo.mpr ⟨Finset.mem_Ioi.mp hki,hkj⟩
    have hcard : binaryHookLeg rows i c ≤ j.val-i.val-1 := by
      rw [← Fin.card_Ioo]
      exact Finset.card_le_card hs
    have hij' : i.val < j.val := hij
    unfold binaryHookLength
    omega

/-- The hook lengths in a row and the gaps to lower shifted exponents
partition the integers from one through the row's shifted exponent. -/
theorem binaryHook_row_partition {s : ℕ} {rows : Fin s → ℕ} (hrows : Antitone rows) (i : Fin s) :
    (Finset.range (rows i)).image (binaryHookLength rows i) ∪
      (Finset.Ioi i).image (binaryHookGap rows i) =
        Finset.Icc 1 (binaryShiftedPartition rows i) := by
  classical
  let H := (Finset.range (rows i)).image (binaryHookLength rows i)
  let G := (Finset.Ioi i).image (binaryHookGap rows i)
  have hdis : Disjoint H G := by
    apply Finset.disjoint_left.mpr
    intro t ht hg
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hg
    exact binaryHookLength_ne_gap hrows (Finset.mem_Ioi.mp hj) (Finset.mem_range.mp hc) he.symm
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    rcases Finset.mem_union.mp ht with hh|hg
    · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hh
      exact Finset.mem_Icc.mpr ⟨binaryHookLength_pos (Finset.mem_range.mp hc),
        binaryHookLength_le_shifted rows i c⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hg
      refine Finset.mem_Icc.mpr ⟨?_,Nat.sub_le _ _⟩
      exact Nat.sub_pos_of_lt (binaryShiftedPartition_strictAnti hrows (Finset.mem_Ioi.mp hj))
  · change (Finset.Icc 1 (binaryShiftedPartition rows i)).card ≤ (H ∪ G).card
    rw [Nat.card_Icc, Nat.add_sub_cancel, Finset.card_union_of_disjoint hdis]
    have hH : H.card = rows i := by
      dsimp only [H]
      rw [Finset.card_image_iff.mpr (binaryHookLength_injOn rows i), Finset.card_range]
    have hG : G.card = weightStaircase s i := by
      dsimp only [G]
      rw [Finset.card_image_iff.mpr (binaryHookGap_injOn hrows i), card_Fin_Ioi]
    rw [hH,hG]
    rfl

theorem binaryHook_row_products {R : Type*} [CommMonoid R] {s : ℕ}
    {rows : Fin s → ℕ} (hrows : Antitone rows) (i : Fin s) (f : ℕ → R) :
    (∏ c ∈ Finset.range (rows i), f (binaryHookLength rows i c)) *
      (∏ j ∈ Finset.Ioi i, f (binaryHookGap rows i j)) =
        ∏ t ∈ Finset.Icc 1 (binaryShiftedPartition rows i), f t := by
  classical
  rw [← binaryHook_row_partition hrows i]
  have hdis : Disjoint ((Finset.range (rows i)).image (binaryHookLength rows i))
      ((Finset.Ioi i).image (binaryHookGap rows i)) := by
    apply Finset.disjoint_left.mpr
    intro t ht hg
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hg
    exact binaryHookLength_ne_gap hrows (Finset.mem_Ioi.mp hj) (Finset.mem_range.mp hc) he.symm
  rw [Finset.prod_union hdis, Finset.prod_image (binaryHookLength_injOn rows i),
    Finset.prod_image (binaryHookGap_injOn hrows i)]

/-- The rank plus a cell's content, using a zero-based column index. -/
def binaryHookContent {s : ℕ} (i : Fin s) (c : ℕ) : ℕ :=
  weightStaircase s i+c+1

private theorem prod_Icc_one_eq_prod_range {R : Type*} [CommMonoid R] (n : ℕ) (f : ℕ → R) :
    (∏ t ∈ Finset.Icc 1 n, f t) = ∏ j ∈ Finset.range n, f (j+1) := by
  have hs : Finset.Icc 1 n = Finset.Ico 1 (n+1) := by ext j; simp
  rw [hs, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  simp only [add_comm 1 _]

private theorem binaryHook_staircase_gaps {R : Type*} [CommMonoid R] {s : ℕ}
    (i : Fin s) (f : ℕ → R) :
    (∏ j ∈ Finset.Ioi i, f (j.val-i.val)) = ∏ k ∈ Finset.range (weightStaircase s i), f (k+1) := by
  have h := binaryHook_row_products (rows := fun _ : Fin s ↦ 0) antitone_const i f
  rw [prod_Icc_one_eq_prod_range] at h
  simp only [Finset.range_zero, Finset.prod_empty, one_mul, binaryShiftedPartition, zero_add,
    binaryHookGap] at h
  rw [← h]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hij : i.val < j.val := (show i < j from Finset.mem_Ioi.mp hj)
  have hi := i.isLt
  have hj' := j.isLt
  congr 1
  unfold weightStaircase
  omega

theorem binaryHook_content_cross_product {R : Type*} [CommMonoid R] {s : ℕ}
    {rows : Fin s → ℕ} (hrows : Antitone rows) (i : Fin s) (f : ℕ → R) :
    (∏ c ∈ Finset.range (rows i), f (binaryHookContent i c)) *
      (∏ j ∈ Finset.Ioi i, f (j.val-i.val)) =
    (∏ c ∈ Finset.range (rows i), f (binaryHookLength rows i c)) *
      (∏ j ∈ Finset.Ioi i, f (binaryHookGap rows i j)) := by
  rw [binaryHook_row_products hrows, prod_Icc_one_eq_prod_range,
    binaryHook_staircase_gaps, mul_comm, binaryShiftedPartition, add_comm (rows i),
    Finset.prod_range_add]
  rfl

theorem binaryHook_content_product {R : Type*} [Field R] {s : ℕ}
    {rows : Fin s → ℕ} (hrows : Antitone rows) (f : ℕ → R)
    (hf : ∀ n : ℕ, 0 < n → f n ≠ 0) :
    (∏ i, ∏ c ∈ Finset.range (rows i),
      f (binaryHookContent i c)/f (binaryHookLength rows i c)) =
    ∏ i, ∏ j ∈ Finset.Ioi i, f (binaryHookGap rows i j)/f (j.val-i.val) := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
  have hhook : (∏ c ∈ Finset.range (rows i), f (binaryHookLength rows i c)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c hc ↦ hf _ (binaryHookLength_pos (Finset.mem_range.mp hc))
  have hgap : (∏ j ∈ Finset.Ioi i, f (j.val-i.val)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hf _ (Nat.sub_pos_of_lt
      (show i.val < j.val from (show i < j from Finset.mem_Ioi.mp hj)))
  apply (div_eq_div_iff hhook hgap).2
  rw [mul_comm (∏ j ∈ Finset.Ioi i, f (binaryHookGap rows i j))]
  exact binaryHook_content_cross_product hrows i f

end Foulkes.FixedScale
