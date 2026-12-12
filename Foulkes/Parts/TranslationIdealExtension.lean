import Foulkes.Parts.TranslationIdealComplex

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial

noncomputable section

variable {a t v q : ℕ}

private theorem mulCochainMonomial_mem_iff (G : Set (TranslationAlphabet a t →₀ ℕ))
    (C : Set (TranslationAlphabet a t)) (m : TranslationAlphabet a t →₀ ℕ)
    (hColon : (exponentIdeal G : Ideal (TranslationPolynomial a t)).colon (Ideal.span {monomial m (1 : ℂ)}) =
      Ideal.span (X '' C)) (p : TranslationPolynomialCochains a t) :
    InTranslationIdeal G (mulCochainMonomial m p) ↔
      ∀ s, p s ∈ (Ideal.span (X '' C) : Ideal (TranslationPolynomial a t)) := by
  apply forall_congr'
  intro s
  change p s * monomial m 1 ∈ _ ↔ _
  rw [← Ideal.mem_colon_span_singleton,hColon]

private theorem divide_translationIdealProject_weight (G : Set (TranslationAlphabet a t →₀ ℕ))
    (S C : Set (TranslationAlphabet a t)) (m : TranslationAlphabet a t →₀ ℕ)
    (hColon : (exponentIdeal G : Ideal (TranslationPolynomial a t)).colon (Ideal.span {monomial m (1 : ℂ)}) =
      Ideal.span (X '' C)) {μ : Fin t → ℕ} {p y : TranslationPolynomialCochains a t}
    (hp : IsCutTranslationWeight S p (v + m.degree) q μ)
    (hy : mulCochainMonomial m y = translationIdealProject G p) :
    IsCutTranslationWeight (S ∪ C) y v q (fun i => μ i - translationExponentContent m i.succ) := by
  have hz := translationIdealProject_weight G S hp
  have hs (s : Finset (Fin t)) (b : TranslationAlphabet a t →₀ ℕ) (hb : b ∈ (y s).support) :
      b + m ∈ (translationIdealProject G p s).support := by
    rw [← hy]
    exact support_mul_monomial_one.2 ⟨b,hb,rfl⟩
  refine ⟨⟨fun s hs' => ?_,?_⟩,?_⟩
  · have he := (congrFun hy s).trans (hz.1.1 s hs')
    exact (mul_eq_zero.1 he).resolve_right (fun hM => one_ne_zero (monomial_eq_zero.1 hM))
  · intro s b hb
    have he := hz.1.2 s _ (hs s b hb)
    refine ⟨Nat.add_right_cancel (by simpa only [map_add] using he.1),?_⟩
    intro i
    have h := he.2 i
    rw [translationExponentContent_add,add_right_comm] at h
    exact Nat.eq_sub_of_add_eq h
  · funext s
    apply (translationTruncate_fixed _ _).2
    intro b hb c hc
    rcases hc with hc | hc
    · have he := (translationTruncate_fixed S _).1 (congrFun hz.2 s) _ (hs s b hb) c hc
      rw [Finsupp.add_apply] at he
      omega
    · by_contra hc0
      have hJ : monomial b (1 : ℂ) ∈ (Ideal.span (X '' C) : Ideal (TranslationPolynomial a t)) := by
        rw [mem_ideal_span_X_image]
        intro u hu
        have he : u = b := by
          by_contra hne
          exact mem_support_iff.1 hu (by rw [coeff_monomial,ite_eq_right (Ne.symm hne)])
        exact ⟨c,hc,by rwa [he]⟩
      rw [← hColon,Ideal.mem_colon_span_singleton,monomial_mul_monomial,one_mul,mem_exponentIdeal] at hJ
      have hBM : b + m ∈ (monomial (b + m) (1 : ℂ)).support := by simp
      have hNo := hs s b hb
      rw [translationIdealProject,exponentIdealProject_support] at hNo
      exact (mem_filter.1 hNo).2 (hJ _ hBM)

private theorem divide_translationIdealProject_weight_le (G : Set (TranslationAlphabet a t →₀ ℕ))
    (m : TranslationAlphabet a t →₀ ℕ) (S : Set (TranslationAlphabet a t))
    {μ : Fin t → ℕ} {p y : TranslationPolynomialCochains a t}
    (hp : IsCutTranslationWeight S p (v + m.degree) q μ)
    (hy : mulCochainMonomial m y = translationIdealProject G p) (hY : y ≠ 0) :
    ∀ i, translationExponentContent m i.succ ≤ μ i := by
  obtain ⟨s,hs⟩ : ∃ s, y s ≠ 0 := by
    by_contra! h0
    exact hY (funext h0)
  obtain ⟨b,hb⟩ := (Finset.nonempty_iff_ne_empty.2 (fun he => hs (support_eq_empty.1 he)))
  have hbs : b + m ∈ (translationIdealProject G p s).support := by
    rw [← hy]
    exact support_mul_monomial_one.2 ⟨b,hb,rfl⟩
  intro i
  have he := ((translationIdealProject_weight G S hp).1.2 s _ hbs).2 i
  rw [translationExponentContent_add] at he
  omega

/-- Positive-degree acyclicity for a monomial ideal inside a cut coefficient ring. -/
def CutTranslationIdealVanishing (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (v : ℕ) (μ : Fin t → ℕ) : Prop :=
  ∀ q p, IsCutTranslationWeight S p v (q + 1) μ → InTranslationIdeal G p → cutTranslationD S p = 0 →
    ∃ y, IsCutTranslationWeight S y v q μ ∧ InTranslationIdeal G y ∧ cutTranslationD S y = p

theorem cutTranslationIdealVanishing_insert (G : Set (TranslationAlphabet a t →₀ ℕ))
    (S C : Set (TranslationAlphabet a t)) (m : TranslationAlphabet a t →₀ ℕ) (v : ℕ) (μ : Fin t → ℕ)
    (hColon : (exponentIdeal G : Ideal (TranslationPolynomial a t)).colon (Ideal.span {monomial m (1 : ℂ)}) =
      Ideal.span (X '' C))
    (hG : IsTranslationIdealStable S G) (hS : IsTranslationStable S) (hT : IsTranslationStable (S ∪ C))
    (hM : translationAllowedExponent S m)
    (hD : ∀ i, translationTruncate S (translationDerivation i (monomial m 1)) = 0)
    (hOld : CutTranslationIdealVanishing S G (v + m.degree) μ)
    (hNew : CutTranslationVanishing (S ∪ C) v (fun i => μ i - translationExponentContent m i.succ)) :
    CutTranslationIdealVanishing S (insert m G) (v + m.degree) μ := by
  intro q p hp hpI hpD
  let T := S ∪ C
  have hST : S ⊆ T := Set.subset_union_left
  have hMiff := mulCochainMonomial_mem_iff G C m hColon
  obtain ⟨y,hy⟩ := exists_divide_translationIdealProject G m hpI
  have hY := divide_translationIdealProject_weight G S C m hColon hp hy
  have hB : InTranslationIdeal G (p - mulCochainMonomial m y) := by
    rw [hy]
    exact sub_translationIdealProject_mem G p
  have hDY : ∀ s, cutTranslationD S y s ∈ (Ideal.span (X '' C) : Ideal (TranslationPolynomial a t)) := by
    apply (hMiff _).1
    have h := cutTranslationD_mem_ideal S G hG hB
    rw [cutTranslationD_sub,cutTranslationD_mulCochainMonomial S m hM hD,hpD,zero_sub] at h
    intro s
    exact (exponentIdeal G : Ideal (TranslationPolynomial a t)).neg_mem_iff.1 (h s)
  have hYClosed : cutTranslationD T y = 0 := by
    rw [← hY.2,cutTranslationD_truncate hST hT]
    funext s
    change translationTruncate T (cutTranslationD S y s) = 0
    rw [← translationTruncate_truncate C T Set.subset_union_right,
      (translationTruncate_eq_zero_iff_mem _ _).2 (hDY s),map_zero]
  have hCorrect :
      ∃ u, IsCutTranslationWeight S u (v + m.degree) q μ ∧
        InTranslationIdeal (insert m G) u ∧ InTranslationIdeal G (p - cutTranslationD S u) := by
    by_cases hy0 : y = 0
    · refine ⟨0,isCutTranslationWeight_zero S μ,fun _ => Ideal.zero_mem _,?_⟩
      have hMy : mulCochainMonomial m y = 0 := by rw [hy0]; funext s; exact zero_mul _
      rw [hMy,sub_zero] at hB
      rwa [cutTranslationD_zero,sub_zero]
    · obtain ⟨u,hu,huD⟩ := hNew q y hY hYClosed
      have hle := divide_translationIdealProject_weight_le G m S hp hy hy0
      have hU := mulCochainMonomial_weight S m hM (hu.mono hST) (fun i => Nat.sub_add_cancel (hle i))
      have hYS : IsCutTranslationWeight S y v (q + 1) (fun i => μ i - translationExponentContent m i.succ) :=
        hY.mono hST
      have hDiff := hYS.sub (cutTranslationD_weight (S := S) (hu.mono hST).1)
      have hTr : cochainTruncate T (y - cutTranslationD S u) = 0 := by
        rw [cochainTruncate_sub,hY.2,← cutTranslationD_truncate hST hT,hu.2,huD,sub_self]
      have hI : InTranslationIdeal G (mulCochainMonomial m (y - cutTranslationD S u)) := by
        apply (hMiff _).2
        intro s
        exact translationTruncate_union_eq_zero (congrFun hDiff.2 s) (congrFun hTr s)
      refine ⟨mulCochainMonomial m u,hU,mulCochainMonomial_mem_insert G m u,?_⟩
      intro s
      have he : (p - cutTranslationD S (mulCochainMonomial m u)) s =
          (p - mulCochainMonomial m y) s + mulCochainMonomial m (y - cutTranslationD S u) s := by
        rw [cutTranslationD_mulCochainMonomial S m hM hD]
        simp only [Pi.sub_apply,mulCochainMonomial,sub_mul]
        abel
      rw [he]
      exact Ideal.add_mem _ (hB s) (hI s)
  obtain ⟨u,hu,huI,huG⟩ := hCorrect
  have hR : cutTranslationD S (p - cutTranslationD S u) = 0 := by
    rw [cutTranslationD_sub,hpD,cutTranslationD_squared hS hu.1,sub_zero]
  obtain ⟨x,hx,hxI,hxD⟩ := hOld q (p - cutTranslationD S u)
    (hp.sub (cutTranslationD_weight (S := S) hu.1)) huG hR
  refine ⟨x + u,hx.add hu,?_ ,?_⟩
  · intro s
    apply Ideal.add_mem _ _ (huI s)
    apply Ideal.span_mono _ (hxI s)
    exact Set.image_mono (Set.subset_insert _ _)
  · rw [cutTranslationD_add,hxD,sub_add_cancel]

/-- A closed cochain in the monomial quotient lifts to a closed cochain in
the coefficient ring when the ideal is acyclic in the next degree. -/
theorem cutTranslationIdeal_closed_lift (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (hS : IsTranslationStable S)
    (μ : Fin t → ℕ) {p : TranslationPolynomialCochains a t} (hp : IsCutTranslationWeight S p v q μ)
    (hVan : CutTranslationIdealVanishing S G v μ)
    (hpProj : translationIdealProject G p = p)
    (hpClosed : InTranslationIdeal G (cutTranslationD S p)) :
    ∃ y, IsCutTranslationWeight S y v q μ ∧ cutTranslationD S y = 0 ∧
      translationIdealProject G y = p := by
  obtain ⟨x,hx,hxI,hxD⟩ := hVan q (cutTranslationD S p) (cutTranslationD_weight hp.1)
    hpClosed (cutTranslationD_squared hS hp.1)
  refine ⟨p - x,hp.sub hx,by rw [cutTranslationD_sub,hxD,sub_self],?_⟩
  funext s
  change exponentIdealProject G (p s - x s) = p s
  rw [exponentIdealProject_sub,(exponentIdealProject_eq_zero G _).2 (hxI s),sub_zero]
  exact congrFun hpProj s

end
end Foulkes.FixedScale.Parts
