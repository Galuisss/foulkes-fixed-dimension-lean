import Foulkes.Parts.TranslationCutVariable

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial

noncomputable section

variable {a t : ℕ}

/-- Positive-degree acyclicity in one outer degree and torus weight. -/
def CutTranslationVanishing (S : Set (TranslationAlphabet a t)) (v : ℕ) (μ : Fin t → ℕ) : Prop :=
  ∀ q p, IsCutTranslationWeight S p v (q + 1) μ → cutTranslationD S p = 0 →
    ∃ y, IsCutTranslationWeight S y v q μ ∧ cutTranslationD S y = p

theorem cutTranslationVanishing_insert (S : Set (TranslationAlphabet a t)) (c : TranslationAlphabet a t)
    (hc : c ∉ S) (hS : IsTranslationStable S) (hT : IsTranslationStable (insert c S))
    (hD : ∀ i, translationTruncate S (translationDerivation i (X c)) = 0)
    (v : ℕ) (μ : Fin t → ℕ) (hBig : CutTranslationVanishing S (v + 1) μ)
    (hSmall : CutTranslationVanishing S v (fun i => μ i - c.val i.succ)) :
    CutTranslationVanishing (insert c S) (v + 1) μ := by
  intro q p hp hClosed
  let T := insert c S
  have hST : S ⊆ T := Set.subset_insert c S
  have hPS : IsCutTranslationWeight S p (v + 1) (q + 1) μ := hp.mono hST
  have hDp := cutTranslationD_weight (S := S) hPS.1
  have hz : cochainTruncate T (cutTranslationD S p) = 0 := by
    rw [← cutTranslationD_truncate hST hT,hp.2,hClosed]
  obtain ⟨x,hx⟩ := exists_divide_cutCochain S c (cutTranslationD S p) hDp.2 hz
  have hX := divide_cutCochain_weight S c hx hDp
  have hXClosed : cutTranslationD S x = 0 := by
    apply mulCochainVariable_eq_zero c
    rw [← cutTranslationD_mulCochainVariable S c hc hD,hx,cutTranslationD_squared hS hPS.1]
  have hCorrect :
      ∃ y, IsCutTranslationWeight S y (v + 1) (q + 1) μ ∧
        cutTranslationD S y = cutTranslationD S p ∧ cochainTruncate T y = 0 := by
    by_cases he : x = 0
    · refine ⟨0,isCutTranslationWeight_zero S μ,?_ ,cochainTruncate_zero T⟩
      have hh : mulCochainVariable c x = 0 := by
        rw [he]
        funext s
        exact zero_mul _
      rw [cutTranslationD_zero,← hx,hh]
    · obtain ⟨y,hy,hdy⟩ := hSmall (q + 1) x hX hXClosed
      have hμ (i : Fin t) : μ i - c.val i.succ + c.val i.succ = μ i :=
        Nat.sub_add_cancel (divide_cutCochain_weight_le S c hx hDp he i)
      refine ⟨mulCochainVariable c y, mulCochainVariable_weight S c hc hy hμ,?_,?_⟩
      · rw [cutTranslationD_mulCochainVariable S c hc hD,hdy,hx]
      · rw [cochainTruncate_mulCochainVariable,ite_eq_left (Set.mem_insert c S)]
  obtain ⟨y,hy,hdy,hTy⟩ := hCorrect
  have he : cutTranslationD S (p - y) = 0 := by rw [cutTranslationD_sub,hdy,sub_self]
  obtain ⟨z,hz,hdz⟩ := hBig q (p - y) (hPS.sub hy) he
  refine ⟨cochainTruncate T z, cochainTruncate_weight T hz.1,?_⟩
  rw [cutTranslationD_truncate hST hT,hdz,cochainTruncate_sub,hp.2,hTy,sub_zero]

theorem cutTranslationVanishing_empty (v : ℕ) (μ : Fin t → ℕ)
    (hRoom : 2 * (∑ i, μ i) ≤ v * a) :
    CutTranslationVanishing (a := a) ∅ v μ := by
  have h (p : TranslationPolynomialCochains a t) : cochainTruncate ∅ p = p := by
    funext s
    exact (translationTruncate_fixed ∅ (p s)).2 (fun _ _ _ hm => (Set.notMem_empty _ hm).elim)
  intro q p hp hClosed
  change cochainTruncate ∅ (polynomialTranslationD p) = 0 at hClosed
  rw [h] at hClosed
  obtain ⟨y,hy,hDy⟩ := polynomialTranslation_vanishing p μ hp.1 hRoom hClosed
  exact ⟨y,⟨hy,h y⟩,(h (polynomialTranslationD y)).trans hDy⟩

private theorem cutTranslationVanishing_of_sum_eq_zero (S : Set (TranslationAlphabet a t)) (v : ℕ)
    (μ : Fin t → ℕ) (hSum : (∑ i, μ i) = 0) :
    CutTranslationVanishing S v μ := by
  intro q p hp _
  have hp0 : p = 0 := by
    funext s
    by_contra hs
    obtain ⟨b,hb⟩ := Finset.nonempty_iff_ne_empty.2 (fun h => hs (support_eq_empty.1 h))
    have hsCard : s.card = q + 1 := Decidable.byContradiction (fun he => hs (hp.1.1 s he))
    have hCardPos : 0 < s.card := by rw [hsCard]; exact Nat.succ_pos q
    obtain ⟨i,hi⟩ := card_pos.1 hCardPos
    have hμ : μ i = 0 := Nat.eq_zero_of_le_zero <|
      (single_le_sum (fun j (_ : j ∈ (univ : Finset (Fin t))) => Nat.zero_le (μ j)) (mem_univ i)).trans_eq hSum
    have he := (hp.1.2 s b hb).2 i
    rw [ite_eq_left hi,hμ] at he
    omega
  exact ⟨0,isCutTranslationWeight_zero S μ,(cutTranslationD_zero S).trans hp0.symm⟩

def translationForbidden (a : ℕ) {t : ℕ} (ha : 0 < a) (J : Finset (Fin t)) :
    Set (TranslationAlphabet a t) :=
  insert (translationHeadLetter a t) ((fun i => translationSingleLetter a i ha) '' (J : Set (Fin t)))

theorem translationForbidden_stable (ha : 0 < a) (J : Finset (Fin t)) :
    IsTranslationStable (translationForbidden a ha J) := by
  intro i m hm
  rcases Set.mem_insert_iff.1 hm with rfl | ⟨j,hj,rfl⟩
  · rw [translationDerivation_head,map_zero]
  · rw [translationDerivation_single]
    by_cases h : i = j
    · rw [ite_eq_left h,translationTruncate_X,ite_eq_left
        (show translationHeadLetter a t ∈ translationForbidden a ha J from Set.mem_insert _ _)]
    · rw [ite_eq_right h,map_zero]

theorem translationSingleLetter_ne_head (ha : 0 < a) (i : Fin t) :
    translationSingleLetter a i ha ≠ translationHeadLetter a t := by
  intro h
  have he := congrArg (fun m : TranslationAlphabet a t => m.val i.succ) h
  simp [translationSingleLetter,translationHeadLetter] at he

/-- The polynomial quotient retaining all nonsingleton letters and any subset of
the singleton letters is acyclic in positive degrees in the uniform room range. -/
theorem cutTranslationVanishing_forbidden (ha : 0 < a) (J : Finset (Fin t)) (v : ℕ) (μ : Fin t → ℕ)
    (hRoom : 2 * (∑ i, μ i) ≤ (v - (J.card + 1)) * a) :
    CutTranslationVanishing (translationForbidden a ha J) v μ := by
  classical
  induction J using Finset.induction_on generalizing v μ with
  | empty =>
    have he : translationForbidden a ha (∅ : Finset (Fin t)) =
        insert (translationHeadLetter a t) (∅ : Set (TranslationAlphabet a t)) := by
      simp [translationForbidden]
    by_cases hv : v = 0
    · apply cutTranslationVanishing_of_sum_eq_zero
      simp only [hv,card_empty,zero_add,Nat.zero_sub,zero_mul] at hRoom
      omega
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv
      have hSmall : 2 * (∑ i, μ i) ≤ k * a := by simpa using hRoom
      rw [he]
      apply cutTranslationVanishing_insert ∅ (translationHeadLetter a t) (Set.notMem_empty _)
        (fun _ _ h => (Set.notMem_empty _ h).elim) (v := k) (μ := μ)
      · rw [← he]
        exact translationForbidden_stable ha ∅
      · intro i
        rw [translationDerivation_head,map_zero]
      · exact cutTranslationVanishing_empty _ μ (hSmall.trans (Nat.mul_le_mul_right a (Nat.le_succ k)))
      · simpa [translationHeadLetter] using cutTranslationVanishing_empty (a := a) k μ hSmall
  | insert j J hj ih =>
    have hT : translationForbidden a ha (insert j J) =
        insert (translationSingleLetter a j ha) (translationForbidden a ha J) := by
      ext m
      simp only [translationForbidden,coe_insert,Set.mem_insert_iff,Set.mem_image]
      constructor
      · rintro (rfl | ⟨i,rfl | hi,rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨i,hi,rfl⟩)
      · rintro (rfl | rfl | ⟨i,hi,rfl⟩)
        · exact Or.inr ⟨j,Or.inl rfl,rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨i,Or.inr hi,rfl⟩
    by_cases hv : v = 0
    · apply cutTranslationVanishing_of_sum_eq_zero
      simp only [hv,Nat.zero_sub,zero_mul] at hRoom
      omega
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv
      let c := translationSingleLetter a j ha
      have hc : c ∉ translationForbidden a ha J := by
        intro hh
        rcases Set.mem_insert_iff.1 hh with he | ⟨i,hi,he⟩
        · exact translationSingleLetter_ne_head ha j he
        · exact hj ((translationSingleLetter_injective ha he) ▸ hi)
      have hSmall : 2 * (∑ i, μ i) ≤ (k - (J.card + 1)) * a := by
        simpa [card_insert_of_notMem hj,Nat.succ_sub_succ_eq_sub] using hRoom
      rw [hT]
      apply cutTranslationVanishing_insert _ c hc (translationForbidden_stable ha J)
      · rw [← hT]
        exact translationForbidden_stable ha (insert j J)
      · intro i
        rw [translationDerivation_single]
        by_cases h : i = j
        · rw [ite_eq_left h,translationTruncate_X,ite_eq_left
            (show translationHeadLetter a t ∈ translationForbidden a ha J from Set.mem_insert _ _)]
        · rw [ite_eq_right h,map_zero]
      · exact ih _ μ (hSmall.trans (Nat.mul_le_mul_right a (Nat.sub_le_sub_right (Nat.le_succ k) _)))
      · refine ih _ _ (le_trans ?_ hSmall)
        exact Nat.mul_le_mul_left _ (sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin t))) => Nat.sub_le _ _)

end
end Foulkes.FixedScale.Parts
