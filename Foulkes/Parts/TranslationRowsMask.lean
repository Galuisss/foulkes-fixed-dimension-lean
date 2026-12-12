import Foulkes.Parts.WordClosedRows
import Foulkes.Parts.TranslationTailAlphabet
import Foulkes.Parts.TranslationSingletonSupport

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {v a t : ℕ}

def nonemptyRows (d : Fin v → ℕ) : Prop := ∀ r, 0 < d r

def singletonRowCount (d : Fin v → ℕ) : ℕ := (univ.filter (fun r => d r = 1)).card

def quotientRows (k : ℕ) (d : Fin v → ℕ) : Prop := nonemptyRows d ∧ singletonRowCount d < k

theorem nonemptyRows_symm (d : Fin v → ℕ) (σ : Equiv.Perm (Fin v)) :
    nonemptyRows (d ∘ σ) ↔ nonemptyRows d :=
  (σ.surjective.forall (p := fun r ↦ 0 < d r)).symm

theorem singletonRowCount_symm (d : Fin v → ℕ) (σ : Equiv.Perm (Fin v)) :
    singletonRowCount (d ∘ σ) = singletonRowCount d := by
  unfold singletonRowCount
  rw [card_filter,card_filter]
  exact Equiv.sum_comp σ (fun r : Fin v => if d r = 1 then (1 : ℕ) else 0)

theorem quotientRows_symm (k : ℕ) (d : Fin v → ℕ) (σ : Equiv.Perm (Fin v)) :
    quotientRows k (d ∘ σ) ↔ quotientRows k d := by
  rw [quotientRows,quotientRows,nonemptyRows_symm,singletonRowCount_symm]

theorem wordTailRowDegree_eq_tailExponent (w : TranslationGridWord v a t) (r : Fin v) :
    wordTailRowDegree w r = (translationTailExponent (translationGridRow w r)).degree := by
  have h := translationTailExponent_head_add (translationGridRow w r)
  have he : (translationGridRow w r).val 0 = (univ.filter (fun p : Fin a => w (r,p) = 0)).card := by
    change colouringContent (fun p : Fin a => w (r,p)) 0 = _
    rw [colouringContent,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin a))) (p := fun p => w (r,p) = 0)
  rw [card_univ,Fintype.card_fin,← he] at hc
  change (translationGridRow w r).val 0 + wordTailRowDegree w r = a at hc
  omega

local instance : DecidableEq (Fin v × Fin a) := Classical.decEq _

theorem wordTailRowDegree_insert (w : TranslationGridWord v a t) (p : Fin v × Fin a)
    (i : Fin t) (h : w p = 0) :
    wordTailRowDegree (Function.update w p i.succ) =
      Function.update (wordTailRowDegree w) p.1 (wordTailRowDegree w p.1 + 1) := by
  funext r
  by_cases hr : r = p.1
  · subst r
    rw [Function.update_self]
    unfold wordTailRowDegree
    have he : (univ.filter fun k : Fin a => Function.update w p i.succ (p.1,k) ≠ 0) =
        insert p.2 (univ.filter fun k : Fin a => w (p.1,k) ≠ 0) := by
      ext k
      simp only [mem_filter,mem_univ,true_and,mem_insert]
      by_cases hk : k = p.2
      · subst k
        have hh : (p.1,p.2) = p := Prod.eta p
        rw [hh,Function.update_self]
        simp
      · rw [Function.update_of_ne (fun h => hk (congrArg Prod.snd h))]
        simp [hk]
    rw [he,card_insert_of_notMem]
    simp [h]
  · rw [Function.update_of_ne hr]
    apply congrArg Finset.card
    ext k
    simp only [mem_filter,mem_univ,true_and]
    rw [Function.update_of_ne (fun h => hr (congrArg Prod.fst h))]

theorem nonemptyRows_maskUpward : RowMaskUpward (a := a) (t := t) (nonemptyRows (v := v)) := by
  intro w p i hP hp r
  rw [wordTailRowDegree_insert w p i hp]
  by_cases hr : r = p.1
  · subst r
    simp
  · rw [Function.update_of_ne hr]
    exact hP r

theorem quotientRows_maskUpward (k : ℕ) : RowMaskUpward (a := a) (t := t) (quotientRows (v := v) k) := by
  intro w p i hP hp
  refine ⟨nonemptyRows_maskUpward _ _ _ hP.1 hp,?_⟩
  refine lt_of_le_of_lt (card_le_card (fun r hr => ?_)) hP.2
  have hOne := (mem_filter.1 hr).2
  rw [wordTailRowDegree_insert w p i hp] at hOne
  by_cases he : r = p.1
  · subst r
    rw [Function.update_self] at hOne
    have hPos := hP.1 p.1
    omega
  · rw [Function.update_of_ne he] at hOne
    exact mem_filter.2 ⟨mem_univ _,hOne⟩

private theorem translationGridExponent_apply_card (w : TranslationGridWord v a t)
    (c : TranslationAlphabet a t) :
    translationGridExponent w c = (univ.filter (fun r => translationGridRow w r = c)).card := by
  simp only [translationGridExponent,Finsupp.finsetSum_apply,Finsupp.single_apply,card_filter]

theorem translationGridExponent_head_zero (w : TranslationGridWord v a t) :
    translationGridExponent w (translationHeadLetter a t) = 0 ↔ nonemptyRows (wordTailRowDegree w) := by
  rw [translationGridExponent_apply_card,card_eq_zero]
  constructor
  · intro h r
    by_contra! he
    have h0 : (translationTailExponent (translationGridRow w r)).degree = 0 := by
      rw [← wordTailRowDegree_eq_tailExponent]
      omega
    have hm := (translationTailExponent_degree_zero_iff _).1 h0
    have he' : r ∈ univ.filter (fun s ↦ translationGridRow w s = translationHeadLetter a t) :=
      mem_filter.2 ⟨mem_univ r,hm⟩
    rw [h] at he'
    exact notMem_empty _ he'
  · intro h
    apply eq_empty_iff_forall_notMem.2
    intro r hr
    have he := (translationTailExponent_degree_zero_iff _).2 (mem_filter.1 hr).2
    exact (Nat.ne_of_gt (h r)) ((wordTailRowDegree_eq_tailExponent _ _).trans he)

theorem translationGridExponent_singleton_count (ha : 0 < a) (w : TranslationGridWord v a t) :
    (∑ i : Fin t, translationGridExponent w (translationSingleLetter a i ha)) =
      singletonRowCount (wordTailRowDegree w) := by
  simp only [translationGridExponent_apply_card,card_filter,singletonRowCount]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  by_cases h : wordTailRowDegree w r = 1
  · obtain ⟨i,hi⟩ := (translationTailExponent_degree_one_iff ha _).1
      ((wordTailRowDegree_eq_tailExponent w r).symm.trans h)
    rw [ite_eq_left h,sum_eq_single i]
    · rw [ite_eq_left hi]
    · intro j _ hj
      rw [ite_eq_right (fun he => hj ((translationSingleLetter_injective ha (hi.symm.trans he)).symm))]
    · simp
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro i _
    rw [ite_eq_right (fun he => h ((wordTailRowDegree_eq_tailExponent w r).trans
      ((translationTailExponent_degree_one_iff ha _).2 ⟨i,he⟩)))]

theorem translationGridCode_nonemptyRows (z : WordEuclidean (Fin v × Fin a) (t + 1)) :
    translationGridCode (wordRowsProject nonemptyRows z) =
      translationTruncate {translationHeadLetter a t} (translationGridCode z) := by
  ext b
  rw [translationTruncate_coeff]
  exact translationGridCode_project_coeff _ _ (fun w =>
    (translationGridExponent_head_zero w).symm.trans (by
      simp [translationAllowedExponent,Set.mem_singleton_iff])) z b

theorem translationGridCode_quotientRows (ha : 0 < a) (k : ℕ)
    (z : WordEuclidean (Fin v × Fin a) (t + 1)) :
    translationGridCode (wordRowsProject (quotientRows k) z) =
      exponentIdealProject (singletonPowerGenerators ha k) (translationTruncate {translationHeadLetter a t}
        (translationGridCode z)) := by
  ext b
  rw [exponentIdealProject_coeff,translationTruncate_coeff,singletonPowerGenerators_dom_iff]
  let Q (b : TranslationAlphabet a t →₀ ℕ) :=
    translationAllowedExponent {translationHeadLetter a t} b ∧
      (∑ i : Fin t, b (translationSingleLetter a i ha)) < k
  have he (w : TranslationGridWord v a t) : quotientRows k (wordTailRowDegree w) ↔ Q (translationGridExponent w) := by
    unfold quotientRows Q
    rw [translationGridExponent_singleton_count]
    exact and_congr_left' ((translationGridExponent_head_zero w).symm.trans (by
      simp [translationAllowedExponent,Set.mem_singleton_iff]))
  rw [translationGridCode_project_coeff _ _ he]
  by_cases h : translationAllowedExponent {translationHeadLetter a t} b <;>
    by_cases h' : (∑ i : Fin t, b (translationSingleLetter a i ha)) < k <;>
      simp [Q,h,h',not_le_of_gt,not_lt.1]

end
end Foulkes.FixedScale.Parts
