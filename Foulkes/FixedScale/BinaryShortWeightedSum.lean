import Foulkes.FixedScale.BinaryWeightedTailBound
import Foulkes.FixedScale.BinaryShortComposition
import Foulkes.FixedScale.BinaryPrincipalLocal

open scoped BigOperators Classical

namespace Foulkes.FixedScale

private theorem binary_factorial_ratio_le {K l : ℕ} (hl : l ≤ K) :
    (K.factorial : ℝ) ≤ (l.factorial : ℝ)*(K : ℝ)^(K-l) := by
  have he : (K.factorial : ℝ) = (l.factorial : ℝ)*
      ∏ j ∈ Finset.range (K-l), ((l+j+1 : ℕ) : ℝ) := by
    rw [show (K.factorial : ℝ) = ((l+(K-l)).factorial : ℝ) by rw [Nat.add_sub_of_le hl],
      Nat.factorial_eq_prod_range_add_one,Finset.prod_range_add,← Nat.factorial_eq_prod_range_add_one]
    push_cast
    rfl
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∏ _ ∈ Finset.range (K-l), (K : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      intro j hj
      have hj' := Finset.mem_range.mp hj
      exact_mod_cast (show l+j+1 ≤ K by omega)
    _ = _ := by rw [Finset.prod_const,Finset.card_range]

private theorem binary_factorialCounts_scale_le {K : ℕ} {m : Fin K → ℕ} {M : ℝ}
    (hM : 0 < M) (hl : (∑ v, m v) ≤ K) :
    let l := ∑ v, m v
    (M^l/M^K)*((K.factorial : ℝ)/(∏ v, ((m v).factorial : ℝ))) ≤
      ((K : ℝ)/M)^(K-l)*(Nat.multinomial Finset.univ m : ℝ) := by
  intro l
  let H := ∏ v, ((m v).factorial : ℝ)
  have hH : 0 < H := by unfold H; positivity
  have hM' : (M^l/M^K) = (1 : ℝ)/M^(K-l) := by
    rw [show M^K = M^(l+(K-l)) by rw [Nat.add_sub_of_le hl],pow_add]
    field_simp [hM.ne']
  have hF : (l.factorial : ℝ) = H*(Nat.multinomial Finset.univ m : ℝ) := by
    unfold l H
    exact_mod_cast (Nat.multinomial_spec Finset.univ m).symm
  rw [hM']
  change _*((K.factorial : ℝ)/H) ≤ _
  calc
    _ ≤ (1/M^(K-l))*(((l.factorial : ℝ)*(K : ℝ)^(K-l))/H) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (binary_factorial_ratio_le hl) hH.le) (by positivity)
    _ = _ := by rw [hF,div_pow]; field_simp [hM.ne',hH.ne']

/-- For fixed exterior degrees, the sum of the actual short heads
weighted by their genuine nonnegative tail coefficients has the
binary loss from the missing positive-color slots. -/
theorem binaryShort_real_weighted_sum_le (A B b : ℝ) (hA : 0 < A) (hB : 0 ≤ B) (hb : 0 < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ {r K d n i j : ℕ}, 0 < K → 4*K ≤ d → 4*K ≤ n →
      d ≤ 2*n → n ≤ 2*d → ∀ {tail : Fin (r+1) → ℕ} (htail : Antitone tail),
      (∑ v, tail v) = K → ∀ {m₀ : Fin K → ℕ}, m₀ ∈ binarySmallCountSet K 0 0 → (∑ v, m₀ v) = K →
      (∏ v, (m₀ v).factorial) = K.factorial →
      ∀ {rows₀ : BinarySmallShapes K} (hrows₀ : rows₀ ∈ binarySmallShapeSet m₀),
      binaryCommonTableauWeight hrows₀ = binaryStandardCount ⟨tail,htail⟩ →
      ∀ {β M : ℝ}, 0 ≤ β → 0 < M → M ≤ d → (K : ℝ) ≤ M → β*M ≤ B → β*(K : ℝ) ≤ 1 →
      (((d+n : ℕ) : ℝ) ≤ A*M ∨ b ≤ β*M) →
      let S := (binarySmallCountSet K i j).filter (fun m ↦ 10*(∑ v, m v) < 9*K)
      (∑ m ∈ S, ∑ rows : ↥(binarySmallShapeSet m),
        (binaryCommonTailCoefficientInt tail i j rows.val : ℝ)*(binaryCommonHeadValue d n m rows.val β 0).re) ≤
      (binaryCommonHeadValue d n m₀ rows₀ β 0).re*D^K*((K : ℝ)/M)^((K+9)/10) := by
  obtain ⟨D,hD,h⟩ := binaryCommonHeadValue_real_ratio_full_slots A B b hA hB hb
  refine ⟨4*D,by positivity,?_⟩
  intro r K d n i j hK hd hn hdn hnd tail htail hsize m₀ hm₀ hl₀ hFac₀ rows₀ hrows₀ hF₀ β M hβ hM
    hMd hKM hβM hβK hreg S
  let P := (binaryCommonHeadValue d n m₀ rows₀ β 0).re
  let x := (K : ℝ)/M
  let loss := (K+9)/10
  let f : ℝ := binaryStandardCount ⟨tail,htail⟩
  have hf : 0 < f := by unfold f; exact_mod_cast binaryStandardCount_pos tail htail
  have hP : 0 < P := by
    obtain ⟨he,hp⟩ := binaryCommonHeadValue_at_real_eq_norm (a := d) (b := n) hK (by omega) hm₀ hrows₀ hβ
    unfold P
    nth_rw 1 [he]
    simpa only [Complex.ofReal_re] using hp
  have hx : 0 ≤ x := by unfold x; positivity
  have hx₁ : x ≤ 1 := (div_le_one hM).2 hKM
  have hFib (m : Fin K → ℕ) (hm : m ∈ S) :
      ∑ rows : ↥(binarySmallShapeSet m), (binaryCommonTailCoefficientInt tail i j rows.val : ℝ)*
        (binaryCommonHeadValue d n m rows.val β 0).re ≤ P*D^K*x^loss*(Nat.multinomial Finset.univ m : ℝ) := by
    have hm' := (Finset.mem_filter.mp hm).1
    have hshort := (Finset.mem_filter.mp hm).2
    let l := ∑ v, m v
    have hl : l ≤ K := (binaryWeightedCounts_ge_total m).trans
      (by have hw := (Finset.mem_filter.mp hm').2; omega)
    have hLoss : loss ≤ K-l := by unfold loss l; omega
    let F := (K.factorial : ℝ)/(∏ v, ((m v).factorial : ℝ))
    let B := P*D^K*(M^l/M^K)*F
    have hB : 0 ≤ B := by unfold B F; positivity
    have hRatio (rows : ↥(binarySmallShapeSet m)) :
        (binaryCommonHeadValue d n m rows.val β 0).re ≤
          B*((binaryCommonTableauWeight rows.property : ℝ)/f) := by
      have hU := h hK hd hn hdn hnd hm' hm₀ hl₀ rows.property hrows₀ hβ hM hMd hβM hβK hreg
      dsimp only at hU
      rw [binaryCommonHookProduct_ratio_eq_tableau_weights rows.property hrows₀,hF₀] at hU
      have hFac₀' : (∏ v, ((m₀ v).factorial : ℝ)) = (K.factorial : ℝ) := by exact_mod_cast hFac₀
      rw [hFac₀'] at hU
      have h' := (div_le_iff₀ hP).1 hU
      exact h'.trans_eq (by unfold B l F f P; ring)
    have hTail : (∑ rows : ↥(binarySmallShapeSet m), (binaryCommonTableauWeight rows.property : ℝ)*
        (binaryCommonTailCoefficientInt tail i j rows.val : ℝ)) ≤ f := by
      unfold f
      exact_mod_cast binaryCommonTailCoefficientInt_weighted_sum_le htail hsize hm'
    calc
      _ ≤ ∑ rows : ↥(binarySmallShapeSet m), (binaryCommonTailCoefficientInt tail i j rows.val : ℝ)*
          (B*((binaryCommonTableauWeight rows.property : ℝ)/f)) := by
        exact Finset.sum_le_sum (fun rows _ ↦ mul_le_mul_of_nonneg_left (hRatio rows)
          (by exact_mod_cast binaryCommonTailCoefficientInt_nonneg htail i j rows.property))
      _ = (B/f)*(∑ rows : ↥(binarySmallShapeSet m), (binaryCommonTableauWeight rows.property : ℝ)*
          (binaryCommonTailCoefficientInt tail i j rows.val : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
      _ ≤ (B/f)*f := mul_le_mul_of_nonneg_left hTail (div_nonneg hB hf.le)
      _ = B := div_mul_cancel₀ _ hf.ne'
      _ ≤ P*D^K*(x^(K-l)*(Nat.multinomial Finset.univ m : ℝ)) := by
        unfold B F
        rw [mul_assoc (P*D^K)]
        exact mul_le_mul_of_nonneg_left (binary_factorialCounts_scale_le hM hl) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc (P*D^K) (x^loss)]
        have ho := pow_le_pow_of_le_one hx hx₁ hLoss
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ho
          (show 0 ≤ (Nat.multinomial Finset.univ m : ℝ) by positivity)) (show 0 ≤ P*D^K by positivity)
  calc
    _ ≤ ∑ m ∈ S, (P*D^K*x^loss)*(Nat.multinomial Finset.univ m : ℝ) := Finset.sum_le_sum hFib
    _ = (P*D^K*x^loss)*(∑ m ∈ S, (Nat.multinomial Finset.univ m : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (P*D^K*x^loss)*(4 : ℝ)^K := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ ↦ by positivity)).trans
        (binaryWeightedMultinomial_sum_countSet_le K i j)
    _ = _ := by rw [mul_pow]; ring

private theorem binaryDiagramOfRows_padTo_eq {r t : ℕ} {rows : Fin r → ℕ}
    (hr : Antitone rows) (hrt : r ≤ t) :
    binaryDiagramOfRows (binaryPadPartitionTo rows t) (binaryPadPartitionTo_antitone hr) =
      binaryDiagramOfRows rows hr := by
  ext ⟨i,j⟩
  rw [_root_.YoungDiagram.mem_cells,_root_.YoungDiagram.mem_cells,mem_binaryDiagramOfRows,
    mem_binaryDiagramOfRows]
  constructor
  · rintro ⟨hit,hj⟩
    by_cases hir : i < r
    · exact ⟨hir,by simpa only [binaryPadPartitionTo,dite_eq_left hir] using hj⟩
    · simp only [binaryPadPartitionTo,dite_eq_right hir,Nat.not_lt_zero] at hj
  · rintro ⟨hir,hj⟩
    exact ⟨hir.trans_le hrt,by simpa only [binaryPadPartitionTo,dite_eq_left hir] using hj⟩

/-- Any full-slot nonzero base has the single degree-one shape of the
tail, including the exact factorial and tableau weights. -/
theorem binaryPrincipal_full_slot_weights {r K : ℕ} (hK : 0 < K)
    {tail : Fin r → ℕ} (htail : Antitone tail) (hsize : (∑ i, tail i) = K)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K 0 0) (hl : (∑ v, m v) = K)
    {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    (hc : binaryCommonTailCoefficient tail 0 0 rows ≠ 0) :
    (∏ v, (m v).factorial) = K.factorial ∧
      binaryCommonTableauWeight hrows = binaryStandardCount ⟨tail,htail⟩ := by
  let : NeZero K := ⟨hK.ne'⟩
  have hmK : binaryWeightedCounts m = K := by simpa using (Finset.mem_filter.mp hm).2
  have hsum : (∑ v : Fin K, v.val*m v) = 0 := by
    unfold binaryWeightedCounts at hmK
    simp only [Nat.add_mul,one_mul,Finset.sum_add_distrib,hl] at hmK
    omega
  have hOther (v : Fin K) (hv : 0 < v.val) : m v = 0 := by
    have hh : v.val*m v ≤ ∑ j : Fin K, j.val*m j :=
      Finset.single_le_sum (f := fun j : Fin K ↦ j.val*m j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    rw [hsum] at hh
    exact (mul_eq_zero.mp (Nat.eq_zero_of_le_zero hh)).resolve_left hv.ne'
  have hm₀ : m 0 = K := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)] at hl
    · exact hl
    · intro v _ hv
      exact hOther v (Nat.pos_of_ne_zero (fun he ↦ hv (Fin.ext he)))
  have hpad : binaryPadPartitionTo (rows 0) (max r K) = binaryPadPartitionTo tail (max r K) := by
    by_contra hneq
    exact hc ((binaryCommonTailCoefficient_one_color hK htail hsize hm hrows hOther).trans (ite_eq_right hneq))
  refine ⟨?_,?_⟩
  · rw [Finset.prod_eq_single_of_mem 0 (Finset.mem_univ 0)]
    · rw [hm₀]
    · intro v _ hv
      rw [hOther v (Nat.pos_of_ne_zero (fun he ↦ hv (Fin.ext he))),Nat.factorial_zero]
  · unfold binaryCommonTableauWeight
    have hp (v : Fin K) (hv : v ≠ 0) : binaryStandardCount ⟨rows v,
        (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows v)).2⟩ = 1 := by
      obtain ⟨hsize',hanti⟩ := binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows v)
      rw [hOther v (Nat.pos_of_ne_zero (fun he ↦ hv (Fin.ext he)))] at hsize'
      have hzero (i : Fin K) : rows v i = 0 := binaryPartition_row_eq_zero_of_size hanti hsize' i (Nat.zero_le _)
      have hH : binaryIntegerHookProduct (rows v) = 1 := by
        unfold binaryIntegerHookProduct
        simp only [hzero,Finset.range_zero,Finset.prod_empty,Finset.prod_const_one]
      have hF := binaryStandardCount_mul_hookProduct (rows v) hanti
      rwa [hH,hsize',mul_one,Nat.factorial_zero] at hF
    rw [Finset.prod_eq_single_of_mem 0 (Finset.mem_univ 0) (fun v _ hv ↦ hp v hv)]
    let h₀ := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows (0 : Fin K))).2
    have hdv : binaryDiagramOfRows (rows 0) h₀ = binaryDiagramOfRows tail htail := by
      rw [← binaryDiagramOfRows_padTo_eq h₀ (le_max_right r K),
        ← binaryDiagramOfRows_padTo_eq htail (le_max_left r K)]
      congr 1
    exact congrArg TauCeti.standardCount hdv

end Foulkes.FixedScale
