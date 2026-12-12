import Foulkes.Parts.TranslationIdealExtension
import Mathlib.Order.PiLex

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

noncomputable section

variable {a t : ℕ}

def translationSingletonEmbedding (ha : 0 < a) : Fin t ↪ TranslationAlphabet a t :=
  ⟨fun i => translationSingleLetter a i ha,translationSingleLetter_injective ha⟩

def singletonPowerGenerators (ha : 0 < a) (k : ℕ) : Set (TranslationAlphabet a t →₀ ℕ) :=
  extendPowerExponent (translationSingletonEmbedding ha) '' {m | (∑ i, m i) = k}

private def degreePowerExponents (t k : ℕ) : Finset (Lex (Fin t → ℕ)) :=
  (univ : Finset (InnerWeights t k)).image (fun m => toLex m.val)

private theorem mem_degreePowerExponents {k : ℕ} (m : Lex (Fin t → ℕ)) :
    m ∈ degreePowerExponents t k ↔ (∑ i, ofLex m i) = k := by
  rw [degreePowerExponents,mem_image]
  constructor
  · rintro ⟨u,_,rfl⟩
    exact (mem_piAntidiag.1 u.property).1
  · intro h
    exact ⟨⟨ofLex m,mem_piAntidiag.2 ⟨h,by simp⟩⟩,mem_univ _,rfl⟩

private theorem earlierPowerGenerator_iff (m u : Lex (Fin t → ℕ)) :
    earlierPowerGenerator (ofLex u) (ofLex m) ↔ m < u :=
  ⟨fun ⟨i,hEq,hgt⟩ => ⟨i,fun j hj => (hEq j hj).symm,hgt⟩,
    fun ⟨i,hEq,hgt⟩ => ⟨i,fun j hj => (hEq j hj).symm,hgt⟩⟩

private theorem extendPowerExponent_degree (e : Fin t ↪ TranslationAlphabet a t) (m : Fin t → ℕ) :
    (extendPowerExponent e m).degree = ∑ i, m i := by
  rw [Finsupp.degree_apply,extendPowerExponent]
  change (Finsupp.embDomain e (Finsupp.equivFunOnFinite.symm m)).sum (fun _ n => n) = _
  rw [Finsupp.sum_embDomain]
  change (Finsupp.equivFunOnFinite.symm m).sum (fun _ n => n) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

private theorem translationSingleton_monomial_derive (ha : 0 < a) (m : Fin t → ℕ) (i : Fin t) :
    translationTruncate {translationHeadLetter a t}
      (translationDerivation i (monomial (extendPowerExponent (translationSingletonEmbedding ha) m) 1)) = 0 := by
  let S : Set (TranslationAlphabet a t) := {translationHeadLetter a t}
  let e : Fin t ↪ TranslationAlphabet a t := translationSingletonEmbedding ha
  have he (c : TranslationAlphabet a t) (hc : c ∈ Set.range e) :
      translationTruncate S (translationDerivation i (X c)) = 0 := by
    obtain ⟨j,rfl⟩ := hc
    change translationTruncate S (translationDerivation i (X (translationSingleLetter a j ha))) = 0
    rw [translationDerivation_single]
    by_cases h : i = j
    · rw [ite_eq_left h,translationTruncate_X,ite_eq_left (Set.mem_singleton _)]
    · rw [ite_eq_right h,map_zero]
  let b := extendPowerExponent e m
  have hSupport (c : TranslationAlphabet a t) (hc : c ∈ b.support) : c ∈ Set.range e := by
    by_contra h
    exact Finsupp.mem_support_iff.1 hc (Finsupp.embDomain_of_notMem_range e _ c h)
  have hProd (s : Finset (TranslationAlphabet a t)) (hs : s ⊆ b.support) :
      translationTruncate S (translationDerivation i (∏ c ∈ s, (X c) ^ b c)) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert c s hc ih =>
      rw [prod_insert hc,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
        ih (fun u hu => hs (mem_insert_of_mem hu)),mul_zero,zero_add,Derivation.leibniz_pow]
      rw [map_nsmul,smul_eq_mul,map_mul,he c (hSupport c (hs (mem_insert_self _ _))),mul_zero,
        nsmul_zero,mul_zero]
  change translationTruncate S (translationDerivation i (monomial b 1)) = 0
  rw [monomial_eq,C_1,one_mul,Finsupp.prod]
  exact hProd b.support (subset_refl _)

private theorem translationSingleton_monomial_allowed (ha : 0 < a) (m : Fin t → ℕ) :
    translationAllowedExponent {translationHeadLetter a t}
      (extendPowerExponent (translationSingletonEmbedding ha) m) := by
  intro c hc
  have hR : c ∉ Set.range (translationSingletonEmbedding (t := t) ha) := by
    rintro ⟨i,hi⟩
    exact translationSingleLetter_ne_head ha i (hi.trans hc)
  exact Finsupp.embDomain_of_notMem_range _ _ _ hR

theorem singletonPower_stable (ha : 0 < a) (k : ℕ)
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (hG : G ⊆ singletonPowerGenerators ha k) :
    IsTranslationIdealStable {translationHeadLetter a t} G := by
  intro i b hb
  obtain ⟨m,hm,rfl⟩ := hG hb
  exact translationSingleton_monomial_derive ha m i

private theorem cutTranslationIdealVanishing_zero_ideal (S : Set (TranslationAlphabet a t))
    (v : ℕ) (μ : Fin t → ℕ) : CutTranslationIdealVanishing S ∅ v μ := by
  intro q p hp hI _
  have hp0 : p = 0 := by
    funext s
    by_contra he
    obtain ⟨b,hb⟩ := Finset.nonempty_iff_ne_empty.2 (fun hz => he (support_eq_empty.1 hz))
    obtain ⟨d,hd,_⟩ := (mem_exponentIdeal _ _).1 (hI s) b hb
    exact Set.notMem_empty d hd
  exact ⟨0,isCutTranslationWeight_zero S μ,fun _ => Ideal.zero_mem _,
    (cutTranslationD_zero S).trans hp0.symm⟩

private theorem cutTranslationIdealVanishing_no_tail (S : Set (TranslationAlphabet a 0))
    (G : Set (TranslationAlphabet a 0 →₀ ℕ)) (v : ℕ) (μ : Fin 0 → ℕ) :
    CutTranslationIdealVanishing S G v μ := by
  intro q p hp _ _
  have hp0 : p = 0 := by
    funext s
    have h := card_le_univ s
    rw [Fintype.card_fin] at h
    exact hp.1.1 s (by omega)
  exact ⟨0,isCutTranslationWeight_zero S μ,fun _ => Ideal.zero_mem _,
    (cutTranslationD_zero S).trans hp0.symm⟩

/-- Positive-degree acyclicity of the power of the singleton-letter ideal,
proved by inserting degree-k generators in descending lexicographic order. -/
theorem cutTranslationIdealVanishing_singletonPower (ha : 0 < a) (k v : ℕ) (μ : Fin t → ℕ)
    (hRoom : 2 * (∑ i, μ i) ≤ (v - t) * a) :
    CutTranslationIdealVanishing {translationHeadLetter a t} (singletonPowerGenerators ha k) (v + k) μ := by
  classical
  by_cases ht : t = 0
  · subst t
    exact cutTranslationIdealVanishing_no_tail _ _ _ _
  let S : Set (TranslationAlphabet a t) := {translationHeadLetter a t}
  let e := translationSingletonEmbedding (t := t) ha
  let L := degreePowerExponents t k
  let enc (m : Lex (Fin t → ℕ)) := extendPowerExponent e (ofLex m)
  let I₀ (m : Lex (Fin t → ℕ)) := enc '' (((L.filter (fun u => m < u)) :
    Finset (Lex (Fin t → ℕ))) : Set (Lex (Fin t → ℕ)))
  have hSingleSet : IsTranslationStable S := by
    intro i m hm
    rw [Set.mem_singleton_iff.1 hm,translationDerivation_head,map_zero]
  have hPrefix : ∀ m ∈ L, CutTranslationIdealVanishing S (insert (enc m) (I₀ m)) (v + k) μ := by
    intro m hm
    let n := (L.filter (fun u => m < u)).card
    suffices hp : ∀ n (m : Lex (Fin t → ℕ)), m ∈ L → (L.filter (fun u => m < u)).card = n →
        CutTranslationIdealVanishing S (insert (enc m) (I₀ m)) (v + k) μ from hp n m hm rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro m hm hn
      have hOld : CutTranslationIdealVanishing S (I₀ m) (v + k) μ := by
        by_cases hNon : (L.filter (fun u => m < u)).Nonempty
        · let m' := (L.filter (fun u => m < u)).min' hNon
          have hm' := min'_mem (L.filter (fun u => m < u)) hNon
          have hLt : m < m' := (mem_filter.1 hm').2
          have he : L.filter (fun u => m < u) = insert m' (L.filter (fun u => m' < u)) := by
            ext x
            simp only [mem_filter,mem_insert]
            constructor
            · intro hx
              have hh : m' ≤ x := min'_le _ _ (mem_filter.2 hx)
              rcases lt_or_eq_of_le hh with h | h
              · exact Or.inr ⟨hx.1,h⟩
              · exact Or.inl h.symm
            · rintro (rfl | ⟨hx,he⟩)
              · exact mem_filter.1 hm'
              · exact ⟨hx,hLt.trans he⟩
          have hCard : (L.filter (fun u => m' < u)).card < n := by
            have hNot : m' ∉ L.filter (fun u => m' < u) := fun hm =>
              lt_irrefl _ (mem_filter.1 hm).2
            rw [he,card_insert_of_notMem hNot] at hn
            omega
          have hI : I₀ m = insert (enc m') (I₀ m') := by
            ext b
            change (∃ u ∈ L.filter (fun u => m < u), enc u = b) ↔ _
            rw [he]
            change (∃ u ∈ insert m' (L.filter (fun u => m' < u)), enc u = b) ↔
              b = enc m' ∨ ∃ u ∈ L.filter (fun u => m' < u), enc u = b
            constructor
            · rintro ⟨u,hu,hb⟩
              rcases mem_insert.1 hu with rfl | hu
              · exact Or.inl hb.symm
              · exact Or.inr ⟨u,hu,hb⟩
            · rintro (rfl | ⟨u,hu,hb⟩)
              · exact ⟨m',mem_insert_self _ _,rfl⟩
              · exact ⟨u,mem_insert_of_mem hu,hb⟩
          rw [hI]
          exact ih _ hCard m' (mem_filter.1 hm').1 rfl
        · have he : I₀ m = ∅ := by
            change Set.image enc ((L.filter (fun u => m < u) : Finset _) : Set _) = ∅
            rw [not_nonempty_iff_eq_empty.1 hNon]
            simp
          rw [he]
          exact cutTranslationIdealVanishing_zero_ideal _ _ _
      let J := univ.filter (fun i : Fin t => ∃ j, i < j ∧ 0 < ofLex m j)
      let C := e '' (J : Set (Fin t))
      have hSC : S ∪ C = translationForbidden a ha J := by
        ext x
        simp [S,C,translationForbidden,e,translationSingletonEmbedding]
      have hJ : J.card + 1 ≤ t := by
        let jmax : Fin t := ⟨t - 1,by omega⟩
        have hSub : J ⊆ (univ : Finset (Fin t)).erase jmax := by
          intro j hj
          refine mem_erase.2 ⟨?_,mem_univ _⟩
          intro h
          subst j
          obtain ⟨l,hl,_⟩ := (mem_filter.1 hj).2
          have hl' := l.isLt
          change t - 1 < l.val at hl
          omega
        have hBound := card_le_card hSub
        have he := card_erase_add_one (mem_univ jmax)
        rw [card_univ,Fintype.card_fin] at he
        omega
      have hColon : (exponentIdeal (I₀ m) : Ideal (TranslationPolynomial a t)).colon
          (Ideal.span {monomial (enc m) (1 : ℂ)}) = Ideal.span (X '' C) := by
        have hI : I₀ m = extendPowerExponent e ''
            {u | (∑ i, u i) = ∑ i, ofLex m i ∧ earlierPowerGenerator u (ofLex m)} := by
          ext b
          constructor
          · rintro ⟨u,hu,rfl⟩
            have he := mem_filter.1 hu
            exact ⟨ofLex u,⟨(mem_degreePowerExponents u).1 he.1 |>.trans
              ((mem_degreePowerExponents m).1 hm).symm,(earlierPowerGenerator_iff m u).2 he.2⟩,rfl⟩
          · rintro ⟨u,⟨hu,he⟩,rfl⟩
            refine ⟨toLex u,mem_filter.2 ⟨?_,(earlierPowerGenerator_iff m (toLex u)).1 he⟩,rfl⟩
            exact (mem_degreePowerExponents _).2 (hu.trans ((mem_degreePowerExponents m).1 hm))
        have hC : C = e '' {i : Fin t | ∃ j, i < j ∧ 0 < ofLex m j} := by
          ext x
          simp only [C,J,Set.mem_image,mem_coe,mem_filter,mem_univ,true_and,Set.mem_ofPred_eq]
        rw [hI,hC]
        exact earlierPowerGenerator_colon e (ofLex m)
      have hGen : I₀ m ⊆ singletonPowerGenerators ha k := by
        rintro _ ⟨u,hu,rfl⟩
        exact ⟨ofLex u,(mem_degreePowerExponents u).1 (mem_filter.1 hu).1,rfl⟩
      have hd : (enc m).degree = k := (extendPowerExponent_degree e _).trans ((mem_degreePowerExponents m).1 hm)
      rw [← hd] at hOld ⊢
      refine cutTranslationIdealVanishing_insert _ S C _ v μ hColon (singletonPower_stable ha k _ hGen)
        hSingleSet ?_ (translationSingleton_monomial_allowed ha _) (translationSingleton_monomial_derive ha _)
        hOld ?_
      · rw [hSC]
        exact translationForbidden_stable ha J
      · rw [hSC]
        apply cutTranslationVanishing_forbidden ha J v
        exact (Nat.mul_le_mul_left _ (sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin t))) => Nat.sub_le _ _)).trans
          (hRoom.trans (Nat.mul_le_mul_right a (Nat.sub_le_sub_left hJ _)))
  by_cases hL : L.Nonempty
  · let m := L.min' hL
    have hm := min'_mem L hL
    have he : singletonPowerGenerators ha k = insert (enc m) (I₀ m) := by
      ext b
      constructor
      · rintro ⟨u,hu,rfl⟩
        have hU : toLex u ∈ L := (mem_degreePowerExponents _).2 hu
        rcases lt_or_eq_of_le (min'_le L _ hU) with h | h
        · exact Set.mem_insert_of_mem _ ⟨toLex u,mem_filter.2 ⟨hU,h⟩,rfl⟩
        · exact Set.mem_insert_iff.2 (Or.inl (congrArg enc h.symm))
      · rintro (rfl | ⟨u,hu,rfl⟩)
        · exact ⟨ofLex m,(mem_degreePowerExponents _).1 hm,rfl⟩
        · exact ⟨ofLex u,(mem_degreePowerExponents _).1 (mem_filter.1 hu).1,rfl⟩
    rw [he]
    exact hPrefix m hm
  · have he : singletonPowerGenerators (t := t) ha k = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro _ ⟨u,hu,rfl⟩
      exact hL ⟨toLex u,(mem_degreePowerExponents _).2 hu⟩
    rw [he]
    exact cutTranslationIdealVanishing_zero_ideal _ _ _

end
end Foulkes.FixedScale.Parts
