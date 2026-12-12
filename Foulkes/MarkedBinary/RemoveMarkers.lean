import Foulkes.MarkedBinary.RestrictionDetection

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

/-- Detection when every ambient marker is used exactly once. -/
def SquarefreeDetection (q a b : ℕ) : Prop :=
  ∀ F : Equation q, F.IsHomogeneous a → (∀ d ∈ F.vars, d.degree = b) →
    (∀ h, F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1) →
    aeval (formalCoefficients b q) F = 0 → F = 0

private def letterEmbedding {n q : ℕ} (E : Fin n ↪ Fin q) : FormLetter n ↪ FormLetter q :=
  Function.Embedding.sumMap (Function.Embedding.refl (Fin 2)) E

private def indexEmbedding {n q : ℕ} (E : Fin n ↪ Fin q) : FormIndex n ↪ FormIndex q :=
  Finsupp.mapDomainEmbedding (letterEmbedding E)

private def markerProjection {b n q : ℕ} (E : Fin n ↪ Fin q) (i : Fin b) (h : Fin q) :
    FactorPolynomial b n :=
  if he : h ∈ Set.range E then X (Sum.inr (i, Classical.choose he)) else 0

private def factorProjection {b n q : ℕ} (E : Fin n ↪ Fin q) :
    FactorPolynomial b q →ₐ[ℂ] FactorPolynomial b n :=
  aeval (Sum.elim (fun p => X (Sum.inl p)) (fun p => markerProjection E p.1 p.2))

private theorem factorProjection_occurrence {b n q : ℕ} (E : Fin n ↪ Fin q)
    (i : Fin b) (j : FormLetter n) :
    factorProjection E (X (factorOccurrence i (letterEmbedding E j))) = X (factorOccurrence i j) := by
  cases j with
  | inl k => simp [factorProjection, factorOccurrence, letterEmbedding, Function.Embedding.coe_sumMap]
  | inr h =>
    have hm : E h ∈ Set.range E := ⟨h,rfl⟩
    have hc : Classical.choose hm = h := E.injective (Classical.choose_spec hm)
    change factorProjection E (X (Sum.inr (i,E h))) = X (Sum.inr (i,h))
    simp only [factorProjection, aeval_X, Sum.elim_inr, markerProjection, dite_eq_left hm, hc]

private theorem factorProjection_occurrence_outside {b n q : ℕ} (E : Fin n ↪ Fin q)
    (i : Fin b) (j : FormLetter q) (hn : j ∉ Set.range (letterEmbedding E)) :
    factorProjection E (X (factorOccurrence i j)) = 0 := by
  cases j with
  | inl k => exact False.elim (hn ⟨Sum.inl k,rfl⟩)
  | inr h =>
    have nh : h ∉ Set.range E := by rintro ⟨p,rfl⟩; exact hn ⟨Sum.inr p,rfl⟩
    simp only [factorProjection, factorOccurrence, aeval_X, Sum.elim_inr, markerProjection,
      dite_eq_right nh]

private theorem factorProjection_formalSplit {b n q : ℕ} (E : Fin n ↪ Fin q) :
    MvPolynomial.map (factorProjection (b:=b) E).toRingHom formalSplit =
      rename (letterEmbedding E) formalSplit := by
  simp only [formalSplit,map_prod,map_sum,map_mul,map_C,map_X,rename_C,rename_X]
  apply Finset.prod_congr rfl
  intro i _
  let t (j : FormLetter q) := C (factorProjection (b:=b) E (X (factorOccurrence i j))) * X j
  change (∑ j, t j) = ∑ j : FormLetter n, C (X (factorOccurrence i j)) * X (letterEmbedding E j)
  calc
    _ = ∑ j ∈ univ.map (letterEmbedding E), t j := by
      symm
      apply Finset.sum_subset (by simp)
      intro j _ hj
      have hno : j ∉ Set.range (letterEmbedding E) := by
        rintro ⟨k,rfl⟩
        exact hj (Finset.mem_map.mpr ⟨k,mem_univ k,rfl⟩)
      simp only [t, factorProjection_occurrence_outside E i j hno,map_zero,zero_mul]
    _ = _ := by
      rw [Finset.sum_map]
      simp only [t,factorProjection_occurrence]

private theorem factorProjection_formalCoefficients {b n q : ℕ} (E : Fin n ↪ Fin q) (d : FormIndex n) :
    factorProjection E (formalCoefficients b q (indexEmbedding E d)) = formalCoefficients b n d := by
  change (factorProjection E).toRingHom (formalSplit.coeff (d.mapDomain (letterEmbedding E))) = _
  rw [← coeff_map, factorProjection_formalSplit,
    coeff_rename_mapDomain _ (letterEmbedding E).injective]
  rfl

private theorem mem_vars_rename_of_injective {σ τ : Type*} {f : σ → τ} (inj : Function.Injective f)
    (F : MvPolynomial σ ℂ) {i : σ} (hi : i ∈ F.vars) : f i ∈ (rename f F).vars := by
  obtain ⟨d,hd,hdi⟩ := (mem_vars_iff_mem_support i).mp hi
  apply (mem_vars_iff_mem_support (f i)).mpr
  refine ⟨d.mapDomain f, ?_, ?_⟩
  · rwa [mem_support_iff, coeff_rename_mapDomain _ inj, ← mem_support_iff]
  · simpa only [Finsupp.mem_support_iff, Finsupp.mapDomain_apply_of_injective inj] using hdi

private theorem eq_degree_embedded_markers {n q : ℕ} (E : Fin n ↪ Fin q)
    (d : FormIndex n) (h : Fin n) :
    coefficientMarkerWeight (E h) (indexEmbedding E d) = coefficientMarkerWeight h d := by
  unfold coefficientMarkerWeight
  change d.mapDomain (letterEmbedding E) (letterEmbedding E (Sum.inr h)) = d (Sum.inr h)
  exact Finsupp.mapDomain_apply_of_injective (letterEmbedding E).injective _ _

theorem lower_marker_support_subset {q : ℕ} (F : Equation q) (J : Finset (Fin q))
    (hF : ∀ h, F.IsWeightedHomogeneous (coefficientMarkerWeight h) (if h∈J then 1 else 0))
    {d : FormIndex q} (hd : d ∈ F.vars) {h : Fin q} (hh : h ∉ J) :
    d (.inr h) = 0 := by
  obtain ⟨m,hm,hdm⟩ := (mem_vars_iff_mem_support d).mp hd
  have hzero := hF h (mem_support_iff.mp hm)
  simp only [hh, ite_false, Finsupp.weight_apply, Finsupp.sum] at hzero
  have hle := Finset.single_le_sum (f:=fun z => m z • coefficientMarkerWeight h z)
    (fun z (_ : z ∈ m.support) => Nat.zero_le _) hdm
  rw [hzero, nsmul_eq_mul, Nat.le_zero, mul_eq_zero] at hle
  exact hle.resolve_left (Finsupp.mem_support_iff.mp hdm)

/-- Detection on exactly the active alphabet applies to equations with inactive
markers in a larger alphabet. -/
theorem markerDetection_of_active_alphabet {a b q : ℕ} (J : Finset (Fin q))
    (detect : SquarefreeDetection J.card a b) (F : Equation q)
    (hom : F.IsHomogeneous a) (formDegree : ∀ d ∈ F.vars, d.degree = b)
    (marked : ∀ h, F.IsWeightedHomogeneous (coefficientMarkerWeight h) (if h∈J then 1 else 0))
    (split : aeval (formalCoefficients b q) F = 0) : F=0 := by
  let n := J.card
  let e : Fin n ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  let E : Fin n ↪ Fin q := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have hrange : Set.range E = (J : Set (Fin q)) := by
    ext j
    constructor
    · rintro ⟨k,rfl⟩
      exact (e k).property
    · intro hj
      exact ⟨e.symm ⟨j,hj⟩,congrArg Subtype.val (e.apply_symm_apply ⟨j,hj⟩)⟩
  have hvars : ↑F.vars ⊆ Set.range (indexEmbedding E) := by
    intro d hd
    have hsup : ↑d.support ⊆ Set.range (letterEmbedding E) := by
      intro j hj
      cases j with
      | inl k => exact ⟨Sum.inl k,rfl⟩
      | inr h =>
        have hh : h ∈ J := by
          by_contra! hn
          exact (Finsupp.mem_support_iff.mp hj) (lower_marker_support_subset F J marked hd hn)
        have hh' : h ∈ Set.range E := by simpa [hrange] using hh
        obtain ⟨k,rfl⟩ := hh'
        exact ⟨Sum.inr k,rfl⟩
    obtain ⟨x,hx⟩ := (Finsupp.mem_range_embDomain_iff (letterEmbedding E) d).mpr hsup
    exact ⟨x,(Finsupp.embDomain_eq_mapDomain (letterEmbedding E) x).symm.trans hx⟩
  obtain ⟨G,hG⟩ := exists_rename_eq_of_vars_subset_range F (indexEmbedding E)
    (indexEmbedding E).injective hvars
  have hhom : G.IsHomogeneous a := by
    rw [← (IsHomogeneous.rename_isHomogeneous_iff (indexEmbedding E).injective),hG]
    exact hom
  have hform : ∀ d ∈ G.vars, d.degree = b := by
    intro d hd
    have hh := mem_vars_rename_of_injective (indexEmbedding E).injective G hd
    rw [hG] at hh
    have he := formDegree (indexEmbedding E d) hh
    change (d.mapDomain (letterEmbedding E)).degree = b at he
    simpa using he
  have hmark (h : Fin n) : G.IsWeightedHomogeneous (coefficientMarkerWeight h) 1 := by
    intro d hd
    have hh : F.coeff (d.mapDomain (indexEmbedding E)) ≠ 0 := by
      rwa [← hG,coeff_rename_mapDomain _ (indexEmbedding E).injective]
    have hweight := marked (E h) hh
    have hm : E h ∈ J := (e h).property
    rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hm)), Finsupp.weight_apply,
      Finsupp.sum_mapDomain_index_inj (indexEmbedding E).injective] at hweight
    simp only [eq_degree_embedded_markers E] at hweight
    exact hweight
  have hsplit : aeval (formalCoefficients b n) G = 0 := by
    rw [← hG,aeval_rename] at split
    have h := congrArg (factorProjection (b:=b) E) split
    have he : (factorProjection (b:=b) E).comp (aeval (formalCoefficients b q ∘ indexEmbedding E)) =
        aeval (formalCoefficients b n) := by
      ext d
      simp only [AlgHom.comp_apply, aeval_X, Function.comp_apply, factorProjection_formalCoefficients]
    simpa only [map_zero, ← AlgHom.comp_apply, he] using h
  rw [← hG,detect G hhom hform hmark hsplit,map_zero]

/-- Detection with fewer ambient markers applies to equations whose inactive
coordinates have weight zero in the larger alphabet. -/
theorem fewerMarkerDetection_of_smaller_alphabets {a b q : ℕ}
    (detect : ∀ n < q, SquarefreeDetection n a b) : FewerMarkerDetection q a b := by
  intro J hJ
  have hnq : J.card < q := by
    simpa using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,hJ⟩)
  exact markerDetection_of_active_alphabet J (detect _ hnq)

end
end Foulkes.MarkedBinary
