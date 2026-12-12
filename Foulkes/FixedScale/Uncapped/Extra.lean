import Foulkes.FixedScale.Uncapped.Strip
import Foulkes.FixedScale.Spatial.Symmetry

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite Foulkes.TailStability

namespace Foulkes.FixedScale.Uncapped

open Parts

noncomputable section

/-- A finite realization of the uncapped coefficient. The radial
degree makes all larger shifted nonsingleton parts irrelevant. -/
def uncappedTerm {r : ℕ} (x : Configuration r) (j : ℕ) : ℝ :=
  ((radialRegrade (r+1) (E (r+2) x.tailSize) *
      completePrefix x.tailSize (shiftedTailAlphabet (r+1) x.tailSize) *
      tailAlternant (r+1)).coeff (shiftedReadExponent (j+1) (fun i ↦ x.rows i.succ)) : ℤ)

private theorem completeWeight_one_eq_sum {R A : Type*} [CommRing R] [Fintype A] (w : A → R) :
    completeWeight w 1 = ∑ a, w a := by
  simpa [powerWeight] using completeWeight_newton w 0

private theorem sum_degreeTwo_weight (t : ℕ) :
    (∑ α : InnerWeights t 2, innerWeight t 2 α) = hAdams t 1 2 := by
  rw [hAdams_eq_completeWeight, completeWeight_eq_sum_piAntidiag]
  change (∑ α : InnerWeights t 2, monomial (stripExponent α.val) (1 : ℤ)) = _
  rw [Finset.sum_coe_sort (Finset.piAntidiag (Finset.univ : Finset (Fin t)) 2)
    (fun α ↦ monomial (stripExponent α) (1 : ℤ))]
  refine Finset.sum_congr rfl (fun α _ ↦ ?_)
  simp only [pow_one]
  change monomial (stripExponent α) (1 : ℤ) = ∏ i : Fin t, (X i : P t) ^ α i
  rw [MvPolynomial.monomial_eq,C_1,one_mul,Finsupp.prod_pow]
  exact Finset.prod_congr rfl (fun i _ ↦ by rw [stripExponent_apply])

private theorem shiftedTail_weightOne_sum (t B : ℕ) :
    completeWeight (shiftedTailAlphabet t B) 1 =
      ∑ h : Fin (B-1), completeWeight
        (fun α : InnerWeights t (h.val+2) ↦ X 0^(h.val+1)*rename Fin.succ (innerWeight t (h.val+2) α)) 1 := by
  rw [completeWeight_one_eq_sum]
  simp_rw [completeWeight_one_eq_sum]
  rw [← Equiv.sum_comp (nonsingletonIndex (t := t) (B := B)) (shiftedTailAlphabet t B)]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro α _
  change shiftedTailPart (stripExponent α.val) = _
  rw [shiftedTailPart]
  have hd := nonsingleton_degree (⟨h,α⟩ : NonsingletonAlphabet t B)
  change (stripExponent α.val).degree = h.val+2 at hd
  rw [hd,show h.val+2-1 = h.val+1 by omega]
  simp only [innerWeight,rename_monomial]
  change monomial _ (1 : ℤ) =
    (monomial (Finsupp.single 0 1) 1 : P (t+1))^(h.val+1)*monomial _ 1
  simp only [monomial_pow,monomial_mul_monomial,one_pow,Finsupp.smul_single,smul_eq_mul,mul_one]
  congr 2
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [Finsupp.add_apply,Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
    simp
  | succ i =>
    rw [Finsupp.add_apply,Finsupp.mapDomain_apply_of_injective (Fin.succ_injective t)]
    simp

/-- The degree-two tail part contributes one radial power times
the degree-two complete symmetric polynomial. All other terms
have Schur-positive radial slices. -/
theorem shiftedTail_prefix_split (t B : ℕ) (hB : 2 ≤ B) :
    ∃ G : P (t+1), PositiveSlices (MvPolynomial.finSuccEquiv ℤ t G) ∧
      completePrefix B (shiftedTailAlphabet t B) =
        1+X 0*rename Fin.succ (hAdams t 1 2)+G := by
  let f (h : Fin (B-1)) := completeWeight
    (fun α : InnerWeights t (h.val+2) ↦ X 0^(h.val+1)*rename Fin.succ (innerWeight t (h.val+2) α)) 1
  let a : Fin (B-1) := ⟨0,by omega⟩
  let G₁ := ∑ h ∈ (Finset.univ : Finset (Fin (B-1))).erase a, f h
  let G₂ := ∑ h ∈ Finset.range (B-1), completeWeight (shiftedTailAlphabet t B) (h+2)
  have hG₁ : PositiveSlices (MvPolynomial.finSuccEquiv ℤ t G₁) := by
    unfold G₁
    rw [map_sum]
    exact PositiveSlices.sum _ _ (fun h _ ↦ shiftedTail_shell_positiveSlices t (h.val+2) 1 (h.val+1))
  have hG₂ : PositiveSlices (MvPolynomial.finSuccEquiv ℤ t G₂) := by
    unfold G₂
    rw [map_sum]
    exact PositiveSlices.sum _ _ (fun h _ ↦ shiftedTail_weight_positiveSlices t (h+2) B)
  have hfa : f a = X 0*rename Fin.succ (hAdams t 1 2) := by
    unfold f a
    simp only [Fin.val_mk,Nat.zero_add,pow_one,completeWeight_one_eq_sum,← mul_sum,← map_sum]
    rw [sum_degreeTwo_weight]
  refine ⟨G₁+G₂,by rw [map_add]; exact hG₁.add hG₂,?_⟩
  unfold completePrefix
  rw [show B+1 = (B-1)+1+1 by omega,Finset.sum_range_succ',Finset.sum_range_succ',
    completeWeight_zero,shiftedTail_weightOne_sum]
  change G₂+(∑ h, f h)+1 = _
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ a),hfa]
  unfold G₁
  ring

private theorem firstOne_symmetric {t : ℕ} (p : P (t+1)) (hp : p.IsSymmetric) :
    (firstOne t p).IsSymmetric := by
  intro σ
  have h : (rename σ : P t →ₐ[ℤ] P t).comp (firstOne t) =
      (firstOne t).comp (rename (Spatial.extend σ)) := by
    apply algHom_ext
    intro i
    change rename σ (firstOne t (X i)) = firstOne t (rename (Spatial.extend σ) (X i))
    rw [rename_X]
    cases i using Fin.cases <;> simp [Spatial.extend]
  exact (DFunLike.congr_fun h p).trans (congrArg (firstOne t) (hp (Spatial.extend σ)))

private theorem radialSlice_symmetric {t : ℕ} (p : P (t+1)) (hp : p.IsSymmetric) (d : ℕ) :
    (((MvPolynomial.finSuccEquiv ℤ t) (radialRegrade t p)).coeff d).IsSymmetric := by
  have he (i : ℕ) : (MvPolynomial.finSuccEquiv ℤ t) (radialRegrade t (homogeneousComponent i p)) =
      Polynomial.monomial i (firstOne t (homogeneousComponent i p)) := by
    rw [radialRegrade_homogeneous (homogeneousComponent_isHomogeneous _ _),
      map_mul,map_pow,finSuccEquiv_X_zero,finSuccEquiv_rename,mul_comm,
      Polynomial.C_mul_X_pow_eq_monomial]
  rw [← sum_homogeneousComponent p,map_sum,map_sum,Polynomial.finsetSum_coeff]
  simp_rw [he,Polynomial.coeff_monomial]
  by_cases hd : d < p.totalDegree+1
  · rw [Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr hd)]
    · simp only [ite_true]
      exact firstOne_symmetric _ (homogeneousComponent_symmetric p hp d)
    · intro j _ hj
      simp [hj]
  · rw [Finset.sum_eq_zero (fun j hj ↦ by have hh := Finset.mem_range.mp hj; simp [show j ≠ d by omega])]
    intro _
    exact map_zero _

private theorem coeff_mul_hAdams_two_ge {t : ℕ} {p : P (t+1)} (hs : p.IsSymmetric)
    (hp : SchurPositive p) {ν η : Fin (t+1) → ℕ} (hν : Antitone ν) (hη : Horizontal ν η 2) :
    (p*stripAlternant (weightStaircase (t+1))).coeff (stripExponent (youngShifted η)) ≤
      (hAdams (t+1) 1 2*(p*stripAlternant (weightStaircase (t+1)))).coeff (stripExponent (youngShifted ν)) := by
  rw [coeff_hAdams_mul_symmetric p hs ν hν 2]
  let q := p*stripAlternant (weightStaircase (t+1))
  let e := stripExponent (youngShifted η)
  have hAll (g : Fin (t+1) →₀ ℕ)
      (hg : g ∈ q.support.filter (fun e => StrictAnti (fun i => e i))) :
      0 ≤ if Horizontal ν (youngUnshifted fun i => g i) 2 then q.coeff g else 0 := by
    by_cases hg' : Horizontal ν (youngUnshifted fun i => g i) 2
    · rw [ite_eq_left hg']
      have hstrict := (Finset.mem_filter.mp hg).2
      have h := hp (youngUnshifted (fun i => g i)) (youngUnshifted_antitone _ hstrict)
      rw [youngShifted_unshifted _ hstrict] at h
      convert h using 2
      ext i
      simp
    · rw [ite_eq_right hg']
  change q.coeff e ≤ _
  by_cases he : q.coeff e = 0
  · rw [he]
    exact Finset.sum_nonneg hAll
  · have he' : e ∈ q.support.filter (fun e => StrictAnti (fun i => e i)) :=
      Finset.mem_filter.mpr ⟨mem_support_iff.mpr he,by simpa only [e,stripExponent_apply] using youngShifted_strictAnti _ hη.sorted⟩
    refine le_trans ?_ (Finset.single_le_sum hAll he')
    have hν' : youngUnshifted (fun i ↦ e i) = η := by
      funext i
      simp [e,youngUnshifted,youngShifted]
    rw [hν',ite_eq_left hη]

theorem shiftTerm_regraded_any {r : ℕ} (x : Configuration r) (d : ℕ) (ν : Fin (r+1) → ℕ) :
    shiftTerm x d ν =
      ((radialRegrade (r+1) (E (r+2) x.tailSize)*tailAlternant (r+1)).coeff
        ((stripExponent (youngShifted ν)).cons (d+∑ i, ν i)) : ℤ) := by
  let t := r+1
  let e := stripExponent (Fin.cons d (youngShifted ν))
  let D := (stripExponent (youngShifted ν)).cons (d+∑ i, ν i)
  let C := ∑ i : Fin t, weightStaircase t i
  have hshift : radialExponent t e = D+Finsupp.single 0 C := by
    ext i
    cases i using Fin.cases with
    | zero =>
      simp only [radialExponent_zero,Finsupp.degree_eq_sum, e,D,Finsupp.add_apply,
        Finsupp.cons_zero,Finsupp.single_eq_same,Fin.sum_univ_succ,stripExponent_apply,
        Fin.cons_zero,Fin.cons_succ,youngShifted,Finset.sum_add_distrib,C,add_assoc]
      rw [Fin.sum_univ_succ ν,add_assoc]
    | succ i =>
      simp only [radialExponent_succ,e,D,Finsupp.cons_succ,Finsupp.add_apply,
        Finsupp.single_eq_of_ne (Fin.succ_ne_zero i),add_zero,stripExponent_apply,Fin.cons_succ]
  unfold shiftTerm
  apply congrArg (fun z : ℤ ↦ (z : ℝ))
  change (E (t+1) x.tailSize*tailAlternant t).coeff e = _
  rw [← coeff_radialRegrade,map_mul,radialRegrade_tailAlternant,hshift]
  rw [mul_comm (X 0 ^ C),← mul_assoc,coeff_mul_radial_pow]

set_option maxHeartbeats 800000 in
/-- The genuine uncapped coefficient contains the common source bound
and the extra target term obtained from any horizontal two-strip. -/
theorem common_add_extra_le_uncapped {r : ℕ} (x : Configuration r) (j : ℕ) (hj : j < x.second)
    {η : Fin (r+1) → ℕ} (hη : Horizontal (fun i ↦ x.rows i.succ.succ) η 2) :
    commonTerm x j+shiftTerm x (x.second-(j+1)+1) η ≤ uncappedTerm x j := by
  let t := r+1
  let ν : Fin t → ℕ := fun i ↦ x.rows i.succ.succ
  let d := x.second-(j+1)
  let D := x.tailSize-(j+1)
  let Q := radialRegrade t (E (t+1) x.tailSize)
  let H := X 0*rename Fin.succ (hAdams t 1 2)
  let Δ := tailAlternant t
  let u := stripExponent (youngShifted ν)
  let w := stripExponent (youngShifted η)
  let p := ((MvPolynomial.finSuccEquiv ℤ t) Q).coeff (D-1)
  have hν : Antitone ν := fun _ _ h ↦ x.sorted (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr h))
  have hs : (∑ i, η i)+2 = x.tail := hη.size
  have hx : x.tailSize = x.second+x.tail := by
    rw [Configuration.tailSize,Fin.sum_univ_succ,Configuration.tail]
  have hB : 2 ≤ x.tailSize := by omega
  have hD : D = d+x.tail := by unfold D d; omega
  have hD₀ : 0 < D := by omega
  have hsrad : d+1+(∑ i, η i) = D-1 := by omega
  obtain ⟨G,hG,hSplit⟩ := shiftedTail_prefix_split t x.tailSize hB
  have hQ := radialRegrade_E_positiveSlices t x.tailSize
  have hp : SchurPositive p := schurPositive_of_mem_orbitSums (hQ (D-1))
  have hp' : p.IsSymmetric := radialSlice_symmetric _ (E_isSymmetric _ _) (D-1)
  have hG' : 0 ≤ (Q*G*Δ).coeff (u.cons D) := by
    rw [show Δ = tailAlternant t from rfl,coeff_finSucc_mul_tailAlternant]
    have he := hQ.mul hG
    rw [← map_mul] at he
    exact schurPositive_of_mem_orbitSums (he D) ν hν
  have hcoef : (Q*H*Δ).coeff (u.cons D) =
      (hAdams t 1 2*(p*stripAlternant (weightStaircase t))).coeff u := by
    unfold Δ H
    rw [coeff_finSucc_mul_tailAlternant,map_mul,map_mul,finSuccEquiv_X_zero,finSuccEquiv_rename]
    rw [← mul_assoc,Polynomial.coeff_mul_C,show D = (D-1)+1 by omega,Polynomial.coeff_mul_X]
    rw [← mul_assoc,mul_comm _ (hAdams t 1 2),mul_assoc]
  have hterm : (Q*Δ).coeff (w.cons (D-1)) ≤ (Q*H*Δ).coeff (u.cons D) := by
    unfold Δ
    rw [hcoef,coeff_finSucc_mul_tailAlternant]
    exact coeff_mul_hAdams_two_ge hp' hp hν hη
  have hU : shiftedReadExponent (j+1) (fun i ↦ x.rows i.succ) = u.cons D := by
    ext i
    cases i using Fin.cases <;> rfl
  rw [shiftTerm_regraded x j hj,shiftTerm_regraded_any x (d+1) η,uncappedTerm,hSplit,hU,hsrad]
  change ((Q*Δ).coeff (u.cons D) : ℝ)+((Q*Δ).coeff (w.cons (D-1)) : ℝ) ≤
    ((Q*(1+H+G)*Δ).coeff (u.cons D) : ℝ)
  rw [← Int.cast_add,show Q*(1+H+G)*Δ = Q*Δ+Q*H*Δ+Q*G*Δ by ring]
  apply Int.cast_le.mpr
  change _ ≤ (Q*Δ).coeff (u.cons D)+(Q*H*Δ).coeff (u.cons D)+(Q*G*Δ).coeff (u.cons D)
  exact (add_le_add_right hterm _).trans (le_add_of_nonneg_right hG')

end
end Foulkes.FixedScale.Uncapped
