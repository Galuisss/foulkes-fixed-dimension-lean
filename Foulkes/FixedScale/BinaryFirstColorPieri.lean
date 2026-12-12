import Foulkes.FixedScale.BinaryTailPositive
import Foulkes.Parts.VerticalPieri

open scoped BigOperators Classical
open Foulkes.Finite OAI.Problem346.FiniteCharacter MvPolynomial Representation

namespace Foulkes.FixedScale

open Parts Plethysm

private theorem binary_symmetric_eq_of_dominant_coeff {r : ℕ} {p q : MvPolynomial (Fin r) ℤ}
    (hp : p.IsSymmetric) (hq : q.IsSymmetric)
    (hE : ∀ μ : Fin r → ℕ, Antitone μ →
      (p*stripAlternant (weightStaircase r)).coeff (stripExponent (youngShifted μ)) =
      (q*stripAlternant (weightStaircase r)).coeff (stripExponent (youngShifted μ))) : p = q := by
  let A := complexAlternant (weightStaircase r)
  let P := MvPolynomial.map (Int.castRingHom ℂ) p
  let Q := MvPolynomial.map (Int.castRingHom ℂ) q
  have hA : A ≠ 0 := by
    intro he
    have h1 : (stripAlternant (weightStaircase r)).coeff (stripExponent (weightStaircase r)) = 1 := by
      rw [coeff_stripAlternant_strict (weightStaircase r) (weightStaircase r)
        (weightStaircase_strictAnti r) (weightStaircase_strictAnti r),ite_eq_left rfl]
    have hc : A.coeff (stripExponent (weightStaircase r)) = 1 := by
      unfold A complexAlternant
      rw [coeff_map,h1,map_one]
    simp [he] at hc

  have hAlt (p : MvPolynomial (Fin r) ℤ) (hp : p.IsSymmetric) (σ : Equiv.Perm (Fin r)) :
      rename σ (MvPolynomial.map (Int.castRingHom ℂ) p*A) =
        C ((Equiv.Perm.sign σ : ℤ) : ℂ)*(MvPolynomial.map (Int.castRingHom ℂ) p*A) := by
    unfold A
    rw [map_mul,← map_rename,hp σ,rename_complexAlternant]
    ring
  have hEq : P*A = Q*A := by
    apply alternating_eq_of_strict_coeffs (hAlt p hp) (hAlt q hq)
    intro l hl
    let μ := youngUnshifted l
    have hm : youngShifted μ = l := youngShifted_unshifted _ hl
    have hμ : Antitone μ := youngUnshifted_antitone l hl
    have hh := hE μ hμ
    rw [hm] at hh
    simpa only [P,Q,A,complexAlternant,← map_mul,coeff_map] using
      congrArg (Int.castRingHom ℂ) hh
  have hPQ := mul_right_cancel₀ hA hEq
  ext e
  apply Int.cast_injective (α := ℂ)
  have hc := congrArg (fun p ↦ p.coeff e) hPQ
  simp only [P,Q,coeff_map] at hc
  exact hc

noncomputable def binaryFirstColorSchur (r : ℕ) {K : ℕ} (ρ : Fin K → ℕ) : MvPolynomial (Fin r) ℤ :=
  rectangularCauchyCoefficient (innerWeight r 1) (binaryShiftedPartition ρ)

private theorem binaryFirstColorSchur_homogeneous {r K : ℕ} (ρ : Fin K → ℕ) (hρ : Antitone ρ) :
    (binaryFirstColorSchur r ρ).IsHomogeneous (∑ i, ρ i) := by
  let n := ∑ i, ρ i
  have hn : ∑ i, ρ i = Fintype.card (Fin n) := by simp [n]
  obtain ⟨T,hT⟩ := jacobiTrudiYoungCharacter_is_irreducible (Fin n) K ρ hρ hn
  change (rectangularCauchyCoefficient (innerWeight r 1) (youngShifted ρ)).IsHomogeneous n
  rw [Plethysm.eq_weight (by simpa only [Fintype.card_fin] using hn) T.rep hT]
  have h := representationWeight_homogeneous (inner n 1) (T.rep.comp (outer n 1)) (t := r)
  simpa only [Grid,Fintype.card_prod,Fintype.card_fin,mul_one,n] using h

private theorem binaryFirstColorSchur_weylCoeff {r K : ℕ} (ρ : Fin K → ℕ) (hρ : Antitone ρ)
    (τ : Fin r → ℕ) (hτ : Antitone τ) :
    (binaryFirstColorSchur r ρ*stripAlternant (weightStaircase r)).coeff (stripExponent (youngShifted τ)) =
      if binaryPadPartitionTo ρ (max r K) = binaryPadPartitionTo τ (max r K) then 1 else 0 := by
  by_cases hsize : (∑ i, ρ i) = ∑ j, τ j
  · apply Int.cast_injective (α := ℂ)
    have h := binaryPrincipalTail_delta (n := ∑ i, ρ i) hρ hτ rfl hsize.symm
    have hmap := map_rectangularCauchy_innerWeight (r := r) (v := 1) (binaryShiftedPartition ρ)
    rw [← hmap] at h
    unfold binaryFirstColorSchur
    unfold binaryTailAlternant at h
    rw [← map_mul,coeff_map] at h
    rw [mul_comm]
    have ht : binaryShiftedPartition τ = youngShifted τ := rfl
    rw [ht] at h
    split_ifs at h ⊢ with he
    · simpa only [Int.coe_castRingHom,Int.cast_one] using h
    · simpa only [Int.coe_castRingHom,Int.cast_zero] using h
  · have he : binaryPadPartitionTo ρ (max r K) ≠ binaryPadPartitionTo τ (max r K) := by
      intro h
      have hh := congrArg (fun t : Fin (max r K) → ℕ ↦ ∑ i, t i) h
      rw [binaryPadPartitionTo_sum (le_max_right r K),binaryPadPartitionTo_sum (le_max_left r K)] at hh
      exact hsize hh
    rw [ite_eq_right he]
    apply ((binaryFirstColorSchur_homogeneous ρ hρ).mul (stripAlternant_isHomogeneous _)).coeff_eq_zero
    simp only [Finsupp.degree_eq_sum,stripExponent_apply,youngShifted,Finset.sum_add_distrib]
    omega

private theorem binaryPadPartitionTo_injective {r s : ℕ} (hrs : r ≤ s) :
    Function.Injective (fun rows : Fin r → ℕ ↦ binaryPadPartitionTo rows s) := by
  intro ρ τ he
  funext i
  have hi := congrFun he (Fin.castLE hrs i)
  simpa only [binaryPadPartitionTo,Fin.val_castLE,dite_eq_left i.isLt,Fin.eta] using hi

private theorem binaryPadPartitionTo_cut {r s t : ℕ} (rows : Fin r → ℕ)
    (hzero : ∀ i : Fin r, s ≤ i.val → rows i = 0) :
    binaryPadPartitionTo (binaryPadPartitionTo rows s) t = binaryPadPartitionTo rows t := by
  funext i
  by_cases his : i.val < s
  · simp only [binaryPadPartitionTo,dite_eq_left his]
  · by_cases hir : i.val < r
    · simp only [binaryPadPartitionTo,dite_eq_right his,dite_eq_left hir]
      exact (hzero ⟨i.val,hir⟩ (Nat.le_of_not_gt his)).symm
    · simp only [binaryPadPartitionTo,dite_eq_right his,dite_eq_right hir]

private theorem binaryPadPartitionTo_sum_of_support {r s : ℕ} (rows : Fin r → ℕ)
    (hzero : ∀ i : Fin r, s ≤ i.val → rows i = 0) :
    (∑ i, binaryPadPartitionTo rows s i) = ∑ i, rows i := by
  rw [← binaryPadPartitionTo_sum (le_max_right r s),binaryPadPartitionTo_cut rows hzero,
    binaryPadPartitionTo_sum (le_max_left r s)]

private theorem vertical_binaryPadPartitionTo_iff {r s : ℕ} (hrs : r ≤ s)
    (μ ρ : Fin r → ℕ) (k : ℕ) :
    Vertical (binaryPadPartitionTo μ s) (binaryPadPartitionTo ρ s) k ↔ Vertical μ ρ k := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro i j hij
      simpa only [binaryPadPartitionTo,Fin.val_castLE,dite_eq_left i.isLt,dite_eq_left j.isLt,Fin.eta] using
        h.sorted (show Fin.castLE hrs i ≤ Fin.castLE hrs j from hij)
    · intro i
      simpa only [binaryPadPartitionTo,Fin.val_castLE,dite_eq_left i.isLt,Fin.eta] using h.below (Fin.castLE hrs i)
    · intro i
      simpa only [binaryPadPartitionTo,Fin.val_castLE,dite_eq_left i.isLt,Fin.eta] using h.step (Fin.castLE hrs i)
    · simpa only [binaryPadPartitionTo_sum hrs] using h.size
  · intro h
    refine ⟨binaryPadPartitionTo_antitone h.sorted,?_,?_,?_⟩
    · intro i
      by_cases hi : i.val < r
      · simpa only [binaryPadPartitionTo,dite_eq_left hi] using h.below ⟨i.val,hi⟩
      · simp [binaryPadPartitionTo,hi]
    · intro i
      by_cases hi : i.val < r
      · simpa only [binaryPadPartitionTo,dite_eq_left hi] using h.step ⟨i.val,hi⟩
      · simp [binaryPadPartitionTo,hi]
    · simpa only [binaryPadPartitionTo_sum hrs] using h.size

/-- Dual Pieri for the actual first positive color, valid with or
without zero-padding its tail or its alphabet. -/
theorem binaryFirstColorSchur_pieri {r K n k : ℕ} (ρ : Fin K → ℕ) (hρ : Antitone ρ)
    (hρn : (∑ i, ρ i) = n) (hK : n+k ≤ K) :
    esymm (Fin r) ℤ k*binaryFirstColorSchur r ρ =
      ∑ σ ∈ binaryPartitionSet K (n+k), if Vertical σ ρ k then binaryFirstColorSchur r σ else 0 := by
  have hP : (binaryFirstColorSchur r ρ).IsSymmetric := Plethysm.symmetric _
  have hSumS : (∑ σ ∈ binaryPartitionSet K (n+k),
      if Vertical σ ρ k then binaryFirstColorSchur r σ else 0).IsSymmetric := by
    intro p
    rw [map_sum]
    refine Finset.sum_congr rfl (fun σ _ ↦ ?_)
    by_cases h : Vertical σ ρ k
    · rw [ite_eq_left h]
      exact Plethysm.symmetric (v := 1) (binaryShiftedPartition σ) p
    · rw [ite_eq_right h,map_zero]
  apply binary_symmetric_eq_of_dominant_coeff ((esymm_isSymmetric _ _ _).mul hP) hSumS
  intro μ hμ
  rw [mul_assoc,coeff_esymm_mul_symmetric_predecessors _ hP μ hμ k,Finset.sum_mul,coeff_sum]
  let R := max r K
  let μ₀ := binaryPadPartitionTo μ K
  have hKr : K ≤ R := le_max_right _ _
  have hrR : r ≤ R := le_max_left _ _
  have hE (σ : Fin K → ℕ) (hσ : σ ∈ binaryPartitionSet K (n+k)) :
      ((if Vertical σ ρ k then binaryFirstColorSchur r σ else 0)*stripAlternant (weightStaircase r)).coeff
        (stripExponent (youngShifted μ)) =
      if Vertical σ ρ k ∧ binaryPadPartitionTo σ R = binaryPadPartitionTo μ R then 1 else 0 := by
    have hσ' := (binaryPartitionSet_mem_iff.mp hσ).2
    by_cases hv : Vertical σ ρ k
    · simp only [hv,ite_true,true_and]
      exact binaryFirstColorSchur_weylCoeff σ hσ' μ hμ
    · simp [hv]
  have hL (τ : Fin r → ℕ) (hτ : τ ∈ verticalPredecessors μ k) :
      (binaryFirstColorSchur r ρ*stripAlternant (weightStaircase r)).coeff (stripExponent (youngShifted τ)) =
        if binaryPadPartitionTo ρ R = binaryPadPartitionTo τ R then 1 else 0 :=
    binaryFirstColorSchur_weylCoeff ρ hρ τ ((mem_verticalPredecessors _ _ _).mp hτ).sorted
  rw [Finset.sum_congr rfl hE,Finset.sum_congr rfl hL]
  by_cases hSize : (∑ i, μ i) = n+k
  · have hμZ (i : Fin r) (hi : K ≤ i.val) : μ i = 0 :=
      binaryPartition_row_eq_zero_of_size hμ hSize i (hK.trans hi)
    have hμE : binaryPadPartitionTo μ₀ R = binaryPadPartitionTo μ R := binaryPadPartitionTo_cut μ hμZ
    have hμ₀ : μ₀ ∈ binaryPartitionSet K (n+k) := binaryPartitionSet_mem_iff.mpr
      ⟨(binaryPadPartitionTo_sum_of_support μ hμZ).trans hSize,binaryPadPartitionTo_antitone hμ⟩
    rw [Finset.sum_eq_single_of_mem μ₀ hμ₀ (fun σ _ hσ ↦ ite_eq_right (fun h ↦
      hσ (binaryPadPartitionTo_injective hKr (h.2.trans hμE.symm))))]
    by_cases hv : Vertical μ₀ ρ k
    · let τ := binaryPadPartitionTo ρ r
      have hρZ (i : Fin K) (hi : r ≤ i.val) : ρ i = 0 := by
        have hh := hv.below i
        simp only [μ₀,binaryPadPartitionTo,dite_eq_right (Nat.not_lt.mpr hi)] at hh
        exact Nat.eq_zero_of_le_zero hh
      have hρE : binaryPadPartitionTo τ R = binaryPadPartitionTo ρ R := binaryPadPartitionTo_cut ρ hρZ
      have hV : Vertical μ τ k := (vertical_binaryPadPartitionTo_iff hrR μ τ k).mp (by
        rw [hρE,← hμE]
        exact (vertical_binaryPadPartitionTo_iff hKr μ₀ ρ k).mpr hv)
      have hτ : τ ∈ verticalPredecessors μ k := (mem_verticalPredecessors _ _ _).mpr hV
      rw [Finset.sum_eq_single_of_mem τ hτ (fun σ _ hσ ↦ ite_eq_right (fun hz ↦
        hσ (binaryPadPartitionTo_injective hrR (hz.symm.trans hρE.symm)))),
        ite_eq_left hρE.symm,ite_eq_left ⟨hv,hμE⟩]
    · rw [ite_eq_right (fun h ↦ hv h.1)]
      apply Finset.sum_eq_zero
      intro τ ht
      apply ite_eq_right
      intro hp
      have hV := (vertical_binaryPadPartitionTo_iff hrR μ τ k).mpr ((mem_verticalPredecessors _ _ _).mp ht)
      rw [← hp,← hμE] at hV
      exact hv ((vertical_binaryPadPartitionTo_iff hKr μ₀ ρ k).mp hV)
  · have hLL : (∑ τ ∈ verticalPredecessors μ k,
        if binaryPadPartitionTo ρ R = binaryPadPartitionTo τ R then (1 : ℤ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro τ ht
      apply ite_eq_right
      intro hp
      have hs := congrArg (fun z : Fin R → ℕ ↦ ∑ i, z i) hp
      rw [binaryPadPartitionTo_sum hKr,binaryPadPartitionTo_sum hrR,hρn] at hs
      exact hSize (((mem_verticalPredecessors _ _ _).mp ht).size.symm.trans (by rw [← hs]))
    rw [hLL]
    symm
    apply Finset.sum_eq_zero
    intro σ hσ
    apply ite_eq_right
    intro h
    have hs := congrArg (fun z : Fin R → ℕ ↦ ∑ i, z i) h.2
    rw [binaryPadPartitionTo_sum hKr,binaryPadPartitionTo_sum hrR,(binaryPartitionSet_mem_iff.mp hσ).1] at hs
    exact hSize hs.symm

end Foulkes.FixedScale
