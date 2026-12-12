import Foulkes.FixedScale.BinaryTableauDegree
import Foulkes.FixedScale.BinaryTableauHook
import Foulkes.Parts.OrbitProduct
import Foulkes.Parts.SchurProduct
import Foulkes.Parts.ElementaryPositive
import Foulkes.Parts.HorizontalLayers

open scoped BigOperators Classical
open Foulkes.Finite OAI.Problem346.FiniteCharacter MvPolynomial

namespace Foulkes.FixedScale

open Parts

theorem binaryWeylCoeff_sum_X_pow {r n : ℕ} (rows : Fin r → ℕ) (hr : Antitone rows)
    (hn : (∑ v, rows v) = n) :
    (((∑ v : Fin r, X v : MvPolynomial (Fin r) ℤ)^n*stripAlternant (weightStaircase r)).coeff
      (stripExponent (youngShifted rows))) = (binaryStandardCount ⟨rows,hr⟩ : ℤ) := by
  have hT := binaryJacobiTrudi_degree_eq_standardCount (Fin n) rows hr (by simpa only [Fintype.card_fin] using hn)
  apply Int.cast_injective (α := ℝ)
  change _ = (binaryStandardCount ⟨rows,hr⟩ : ℝ)
  rw [← hT]
  unfold stripAlternant jacobiTrudiYoungCharacter
  rw [Finset.mul_sum,coeff_sum,Int.cast_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [coeff_mul_monomial']
  have he : stripExponent (fun i ↦ weightStaircase r (σ i)) ≤ stripExponent (youngShifted rows) ↔
      ∀ i, 0 ≤ jacobiTrudiContent rows σ i := by
    change (∀ i, stripExponent _ i ≤ stripExponent _ i) ↔ _
    simp only [stripExponent_apply]
    exact forall_congr' (fun i ↦ (youngJacobiTrudiContent_nonneg rows σ i).symm)
  have hdiff : stripExponent (youngShifted rows)-stripExponent (fun i ↦ weightStaircase r (σ i)) =
      stripExponent (fun i ↦ (jacobiTrudiContent rows σ i).toNat) := by
    ext i
    simp only [Finsupp.coe_tsub,Pi.sub_apply,stripExponent_apply]
    exact (youngJacobiTrudiContent_toNat rows σ i).symm
  by_cases h : ∀ i, 0 ≤ jacobiTrudiContent rows σ i
  · rw [ite_eq_left (he.mpr h),ite_eq_left h,hdiff,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero,
      youngPermutationRep_one_real]
    have hh := contentColourings_card_eq_coeff (Fin n) r (fun i ↦ (jacobiTrudiContent rows σ i).toNat)
    simp only [Fintype.card_fin] at hh
    rw [← hh]
    push_cast
    ring
  · rw [ite_eq_right (fun hh ↦ h (he.mp hh)),ite_eq_right h]
    simp

theorem binarySum_X_pow_schurPositive (r n : ℕ) :
    SchurPositive ((∑ i : Fin r, X i : MvPolynomial (Fin r) ℤ)^n) := by
  rw [← esymm_one]
  induction n with
  | zero => simpa only [pow_zero,esymm_zero] using schurPositive_esymm r 0
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul (schurPositive_esymm r 1)
      (fun σ ↦ by rw [map_pow,esymm_isSymmetric _ _ _ σ]) (esymm_isSymmetric _ _ _)

private theorem binaryElementary_coeff_bound (r n : ℕ) (rows : Fin r → ℕ) (hr : Antitone rows) :
    ((esymm (Fin r) ℤ n*stripAlternant (weightStaircase r)).coeff (stripExponent (youngShifted rows))) ≤
      if (∑ v, rows v) = n then 1 else 0 := by
  rw [coeff_esymm_mul_alternant_eq_indicatorSum n _ _ (weightStaircase_strictAnti r)
    (youngShifted_strictAnti rows hr)]
  let S := Finset.powersetCard n (Finset.univ : Finset (Fin r))
  let good (s : Finset (Fin r)) : Prop := ∀ v, rows v = if v ∈ s then 1 else 0
  have hgood (s : Finset (Fin r)) :
      (∀ v, youngShifted rows v = weightStaircase r v + if v ∈ s then 1 else 0) ↔ good s := by
    unfold good youngShifted
    apply forall_congr'
    intro v
    rw [add_comm (weightStaircase r v),Nat.add_right_cancel_iff]
  simp_rw [hgood]
  by_cases h : ∃ s ∈ S, good s
  · obtain ⟨s,hs,hg⟩ := h
    have hsum : (∑ v, rows v) = n := by
      rw [Finset.sum_congr rfl (fun v _ ↦ hg v),Finset.sum_boole]
      have hcard := (Finset.mem_powersetCard.mp hs).2
      simpa [Finset.filter_mem_eq_inter,Finset.univ_inter] using hcard
    rw [ite_eq_left hsum]
    have hu (t : Finset (Fin r)) (ht : good t) : t = s := by
      ext v
      have he := (ht v).symm.trans (hg v)
      by_cases h1 : v ∈ t <;> by_cases h2 : v ∈ s <;> simp_all
    rw [Finset.sum_eq_single_of_mem s hs (fun t _ ht ↦ ite_eq_right (fun hz ↦ ht (hu t hz))),ite_eq_left hg]
  · have hz (s : Finset (Fin r)) (hs : s ∈ S) : ¬good s := fun he ↦ h ⟨s,hs,he⟩
    have he : (∑ s ∈ S, if good s then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero (fun s hs ↦ ite_eq_right (hz s hs))
    rw [he]
    split <;> norm_num

/-- An elementary symmetric factor is Schur-dominated by the same
power of the first complete function. -/
theorem binaryElementary_schur_le_sum_X_pow (r n : ℕ) :
    SchurPositive ((∑ v : Fin r, X v : MvPolynomial (Fin r) ℤ)^n-esymm (Fin r) ℤ n) := by
  intro rows hr
  rw [sub_mul,coeff_sub]
  apply sub_nonneg.mpr
  have h := binaryElementary_coeff_bound r n rows hr
  by_cases hn : (∑ v, rows v) = n
  · have hpos := binaryStandardCount_pos rows hr
    rw [ite_eq_left hn] at h
    rw [binaryWeylCoeff_sum_X_pow rows hr hn]
    exact h.trans (by exact_mod_cast (show 1 ≤ binaryStandardCount ⟨rows,hr⟩ from hpos))
  · rw [ite_eq_right hn] at h
    exact h.trans (binarySum_X_pow_schurPositive r n rows hr)

/-- A complete homogeneous factor is Schur-dominated by the same
power of the first complete function. -/
theorem binaryComplete_schur_le_sum_X_pow (r n : ℕ) :
    SchurPositive ((∑ v : Fin (r+1), X v : MvPolynomial (Fin (r+1)) ℤ)^n-hAdams (r+1) 1 n) := by
  intro rows hr
  rw [sub_mul,coeff_sub]
  apply sub_nonneg.mpr
  have h := coeff_hAdams_mul_shiftedAlternant rows (fun _ ↦ 0) n hr antitone_const
  have hδ : youngShifted (fun _ : Fin (r+1) ↦ (0 : ℕ)) = weightStaircase (r+1) := by
    funext v
    simp [youngShifted]
  rw [hδ] at h
  change ((hAdams (r+1) 1 n*stripAlternant (weightStaircase (r+1))).coeff
    (stripExponent (youngShifted rows))) = _ at h
  rw [h]
  split_ifs with hH
  · have hn : (∑ v, rows v) = n := by simpa only [Finset.sum_const_zero,zero_add] using hH.size.symm
    have hpos := binaryStandardCount_pos rows hr
    rw [binaryWeylCoeff_sum_X_pow rows hr hn]
    exact_mod_cast (show 1 ≤ binaryStandardCount ⟨rows,hr⟩ from hpos)
  · exact binarySum_X_pow_schurPositive (r+1) n rows hr

end Foulkes.FixedScale
