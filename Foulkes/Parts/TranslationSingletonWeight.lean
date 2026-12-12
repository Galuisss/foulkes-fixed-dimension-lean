import Foulkes.Parts.TranslationLetterWeight
import Foulkes.Parts.TranslationSingletonSupport
import Foulkes.Parts.HorizontalLayers

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

noncomputable section

variable {a t : ℕ}

abbrev NonheadLetter (a t : ℕ) := {b : TranslationAlphabet a t // b ≠ translationHeadLetter a t}

def isSingletonLetter (ha : 0 < a) (b : NonheadLetter a t) : Prop :=
  ∃ i : Fin t, b.val = translationSingleLetter a i ha

def singletonLetterEquiv (ha : 0 < a) : Fin t ≃ Subtype (isSingletonLetter (t := t) ha) :=
  Equiv.ofBijective (fun i => ⟨⟨translationSingleLetter a i ha,translationSingleLetter_ne_head ha i⟩,⟨i,rfl⟩⟩)
    ⟨fun _ _ h => translationSingleLetter_injective ha (congrArg (fun b => b.val.val) h),
      fun b => by obtain ⟨i,hi⟩ := b.property; exact ⟨i,Subtype.ext (Subtype.ext hi.symm)⟩⟩

def nonsingletonLetterEquiv (ha : 0 < a) :
    {b : NonheadLetter a t // ¬isSingletonLetter ha b} ≃ PartIndex t 2 a := by
  let E := translationTailAlphabet a t
  have hp (b : NonheadLetter a t) :
      ¬isSingletonLetter ha b ↔ 2 ≤ (translationTailExponent b.val).degree := by
    rw [isSingletonLetter,← translationTailExponent_degree_one_iff ha]
    have hn : (translationTailExponent b.val).degree ≠ 0 :=
      (fun h ↦ b.property ((translationTailExponent_degree_zero_iff b.val).1 h))
    omega
  refine
    { toFun := fun b => ⟨(E b.val.val).val,(hp b.val).1 b.property,(E b.val.val).property.2⟩
      invFun := fun p => ?_
      left_inv := ?_
      right_inv := ?_ }
  · let b := E.symm ⟨p.val,Nat.zero_le _,p.property.2⟩
    have hb : translationTailExponent b = p.val :=
      congrArg Subtype.val (E.apply_symm_apply (⟨p.val,Nat.zero_le _,p.property.2⟩ : PartIndex t 0 a))
    have hne : b ≠ translationHeadLetter a t := by
      intro h
      have hd := p.property.1
      rw [← hb,h,translationTailExponent_head] at hd
      simp at hd
    exact ⟨⟨b,hne⟩,(hp ⟨b,hne⟩).2 (by change 2 ≤ (translationTailExponent b).degree; rw [hb]; exact p.property.1)⟩
  · intro b
    exact Subtype.ext (Subtype.ext (E.symm_apply_apply b.val.val))
  · intro p
    apply Subtype.ext
    change (E (E.symm ⟨p.val,Nat.zero_le _,p.property.2⟩)).val = p.val
    rw [Equiv.apply_symm_apply]

private theorem translationWeightExponent_split (ha : 0 < a)
    (u : Subtype (isSingletonLetter (t := t) ha) →₀ ℕ)
    (w : {b : NonheadLetter a t // ¬isSingletonLetter ha b} →₀ ℕ) :
    (embedExponent (isSingletonLetter ha) u + embedExponent (fun b => ¬isSingletonLetter ha b) w).sum
      (fun c j => j • translationTailExponent c.val) =
        u.sum (fun c j => j • translationTailExponent c.val.val) +
        w.sum (fun c j => j • translationTailExponent c.val.val) := by
  have hZero (c : NonheadLetter a t) : (0 : ℕ) • translationTailExponent c.val = 0 := zero_nsmul _
  have hAdd (c : NonheadLetter a t) (i j : ℕ) :
      (i+j) • translationTailExponent c.val =
        i • translationTailExponent c.val + j • translationTailExponent c.val :=
    add_nsmul _ _ _
  rw [Finsupp.sum_add_index' hZero hAdd]
  simp only [embedExponent,Finsupp.sum_embDomain]
  rfl

private theorem translationSingleton_count_embed (ha : 0 < a)
    (u : Subtype (isSingletonLetter (t := t) ha) →₀ ℕ)
    (w : {b : NonheadLetter a t // ¬isSingletonLetter ha b} →₀ ℕ) :
    (∑ i : Fin t, embedExponent (· ≠ translationHeadLetter a t)
      (embedExponent (isSingletonLetter ha) u + embedExponent (fun b => ¬isSingletonLetter ha b) w)
      (translationSingleLetter a i ha)) = u.degree := by
  rw [Finsupp.degree_eq_sum,← Equiv.sum_comp (singletonLetterEquiv ha)]
  refine sum_congr rfl (fun i _ => ?_)
  let b : NonheadLetter a t := ⟨translationSingleLetter a i ha,translationSingleLetter_ne_head ha i⟩
  have hb : isSingletonLetter ha b := ⟨i,rfl⟩
  rw [embedExponent_apply (fun x => x ≠ translationHeadLetter a t) _ _ b.property,Finsupp.add_apply,
    embedExponent_apply (isSingletonLetter ha) _ _ hb,
    embedExponent_apply_zero (fun b => ¬isSingletonLetter ha b) _ _ (not_not_intro hb),add_zero]
  rfl

set_option maxHeartbeats 1000000 in
/-- The cutoff on singleton letters truncates the ordinary complete-polynomial convolution. -/
theorem translationQuotientWeight_singletonPower (ha : 0 < a) (k v : ℕ) :
    translationQuotientWeight {translationHeadLetter a t} (singletonPowerGenerators ha k) v =
      ∑ c : Fin (v+1), if c.val < k then plethysmWeight t 1 c.val *
        PowerSeries.coeff (v-c.val) (nonSingletons t a) else 0 := by
  rw [translationQuotientWeight_allowed]
  change (∑ b : DegreeExponent (NonheadLetter a t) v,
    if ∃ d ∈ singletonPowerGenerators ha k, d ≤ embedExponent (· ≠ translationHeadLetter a t) b.val then
      0 else monomial (b.val.sum fun c j => j • translationTailExponent c.val) 1) = _
  let E := splitDegreeExponent (isSingletonLetter (t := t) ha) v
  rw [← Equiv.sum_comp E.symm]
  rw [Fintype.sum_sigma (fun z : Σ c : Fin (v+1),
    DegreeExponent (Subtype (isSingletonLetter (t := t) ha)) c.val ×
      DegreeExponent {b : NonheadLetter a t // ¬isSingletonLetter ha b} (v-c.val) =>
    if ∃ d ∈ singletonPowerGenerators ha k, d ≤ embedExponent (· ≠ translationHeadLetter a t) (E.symm z).val
      then 0 else monomial ((E.symm z).val.sum fun c j => j • translationTailExponent c.val) 1)]
  apply sum_congr rfl
  intro c _
  let Sing (b : Subtype (isSingletonLetter (t := t) ha)) : P t := monomial (translationTailExponent b.val.val) 1
  let Non (b : {b : NonheadLetter a t // ¬isSingletonLetter ha b}) : P t := monomial (translationTailExponent b.val.val) 1
  have hSing : completeWeight Sing c.val = plethysmWeight t 1 c.val := by
    rw [plethysmWeight_one_inner,hAdams_eq_completeWeight]
    rw [← completeWeight_equiv (singletonLetterEquiv ha) Sing c.val]
    apply congrArg (fun w : Fin t → P t => completeWeight w c.val)
    funext i
    change monomial (translationTailExponent (translationSingleLetter a i ha)) 1 = X i ^ 1
    rw [translationTailExponent_single,pow_one]
    rfl
  have hNon : completeWeight Non (v-c.val) = PowerSeries.coeff (v-c.val) (nonSingletons t a) := by
    rw [nonSingletons_eq_completeSeries]
    exact completeWeight_equiv (nonsingletonLetterEquiv ha) (fun m => (monomial m.val 1 : P t)) _
  rw [← hSing,← hNon]
  let f (u : DegreeExponent (Subtype (isSingletonLetter (t := t) ha)) c.val)
      (w : DegreeExponent {b : NonheadLetter a t // ¬isSingletonLetter ha b} (v-c.val)) : P t :=
    if c.val < k then monomial (u.val.sum fun x j => j • translationTailExponent x.val.val) 1 *
      monomial (w.val.sum fun x j => j • translationTailExponent x.val.val) 1 else 0
  calc
    _ = ∑ zw : DegreeExponent (Subtype (isSingletonLetter (t := t) ha)) c.val ×
        DegreeExponent {b : NonheadLetter a t // ¬isSingletonLetter ha b} (v-c.val), f zw.1 zw.2 := by
      apply sum_congr rfl
      rintro ⟨u,w⟩ _
      let b := embedExponent (isSingletonLetter ha) u.val +
        embedExponent (fun x => ¬isSingletonLetter ha x) w.val
      let B := embedExponent (· ≠ translationHeadLetter a t) b
      change (if ∃ d ∈ singletonPowerGenerators ha k, d ≤ B then 0
        else monomial (b.sum fun x j => j • translationTailExponent x.val) 1) = f u w
      have hd : (∃ d ∈ singletonPowerGenerators ha k, d ≤ B) ↔ k ≤ c.val := by
        rw [singletonPowerGenerators_dom_iff]
        change k ≤ (∑ i : Fin t, embedExponent (· ≠ translationHeadLetter a t)
          (embedExponent (isSingletonLetter ha) u.val + embedExponent (fun x => ¬isSingletonLetter ha x) w.val)
          (translationSingleLetter a i ha)) ↔ _
        rw [translationSingleton_count_embed,u.property]
      by_cases h : c.val < k
      · rw [ite_eq_right (fun hB => (not_le_of_gt h) (hd.1 hB))]
        change monomial ((embedExponent (isSingletonLetter ha) u.val +
          embedExponent (fun x => ¬isSingletonLetter ha x) w.val).sum
          fun x j => j • translationTailExponent x.val) 1 = _
        rw [translationWeightExponent_split]
        symm
        simp only [f,ite_eq_left h,monomial_mul_monomial,one_mul]
      · rw [ite_eq_left (hd.2 (Nat.le_of_not_gt h))]
        exact (ite_eq_right h).symm
    _ = _ := by
      by_cases h : c.val < k
      · rw [ite_eq_left h,completeWeight_monomial_eq_degreeExponent,completeWeight_monomial_eq_degreeExponent]
        rw [Fintype.sum_prod_type,sum_mul]
        simp_rw [f,ite_eq_left h,mul_sum]
      · simp [f,h]

theorem translationQuotientWeight_nonempty (ha : 0 < a) (v : ℕ) :
    translationQuotientWeight {translationHeadLetter a t} ∅ v =
      PowerSeries.coeff v (nonemptyParts t a) := by
  have hEq : translationQuotientWeight {translationHeadLetter a t} ∅ v =
      translationQuotientWeight {translationHeadLetter a t} (singletonPowerGenerators ha (v+1)) v := by
    unfold translationQuotientWeight
    apply sum_congr rfl
    intro b _
    have hbound : (∑ i : Fin t, b.val (translationSingleLetter a i ha)) ≤ v := by
      conv_rhs => rw [← b.property,Finsupp.degree_eq_sum]
      exact sum_le_sum_of_injOn (fun i : Fin t => translationSingleLetter a i ha)
        (translationSingleLetter_injective ha).injOn (subset_univ _) (fun _ _ => le_rfl)
        (fun c _ _ => Nat.zero_le (b.val c))
    simp only [Set.mem_empty_iff_false,false_and,exists_false,not_false_eq_true,and_true,
      singletonPowerGenerators_dom_iff,not_le_of_gt (Nat.lt_succ_of_le hbound)]
  rw [hEq,translationQuotientWeight_singletonPower,nonsingleton_layers _ _ _ (by omega)]
  simp_rw [ite_eq_left (Fin.isLt _)]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_nbij' (fun c : Fin (v+1) ↦ ⟨v-c.val,by omega⟩)
    (fun c : Fin (v+1) ↦ ⟨v-c.val,by omega⟩)
  · exact fun _ _ => mem_univ _
  · exact fun _ _ => mem_univ _
  · intro c _
    apply Fin.ext
    exact Nat.sub_sub_self (Nat.le_of_lt_succ c.isLt)
  · intro c _
    apply Fin.ext
    exact Nat.sub_sub_self (Nat.le_of_lt_succ c.isLt)
  · intro c _
    rw [Nat.sub_sub_self (Nat.le_of_lt_succ c.isLt),mul_comm]

end
end Foulkes.FixedScale.Parts
