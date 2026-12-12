import Foulkes.Parts.TranslationQuotientCharacter
import Foulkes.Parts.TranslationTailAlphabet
import Foulkes.Parts.PartSeries
import Foulkes.Parts.SplitExponents

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

noncomputable section

variable {a t : ℕ}

def translationWeightExponent (b : TranslationAlphabet a t →₀ ℕ) : Fin t →₀ ℕ :=
  stripExponent (fun i => translationExponentContent b i.succ)

theorem translationWeightExponent_add (b d : TranslationAlphabet a t →₀ ℕ) :
    translationWeightExponent (b+d) = translationWeightExponent b + translationWeightExponent d := by
  ext i
  simp [translationWeightExponent,translationExponentContent_add]

theorem translationWeightExponent_embed (p : TranslationAlphabet a t → Prop)
    (b : Subtype p →₀ ℕ) :
    translationWeightExponent (embedExponent p b) = b.sum (fun c k => k • translationTailExponent c.val) := by
  ext i
  simp only [translationWeightExponent,stripExponent_apply,translationExponentContent,embedExponent,
    Finsupp.sum_embDomain,Finsupp.sum_apply,Finsupp.smul_apply,translationTailExponent,nsmul_eq_mul]
  rfl

private def allowedExponentEquiv (S : Set (TranslationAlphabet a t)) (v : ℕ) :
    DegreeExponent {m : TranslationAlphabet a t // m ∉ S} v ≃
      {b : TranslationOuterDegree a t v // translationAllowedExponent S b.val} where
  toFun b := ⟨⟨embedExponent (· ∉ S) b.val, (embedExponent_degree _ _).trans b.property⟩,
    fun m hm => embedExponent_apply_zero _ _ _ (not_not_intro hm)⟩
  invFun b := ⟨b.val.val.subtypeDomain (· ∉ S),by
    have he := congrArg Finsupp.degree (embedExponent_subtypeDomain (· ∉ S) b.val.val
      (fun x hx => b.property x (not_not.mp hx)))
    rwa [embedExponent_degree,b.val.property] at he⟩
  left_inv b := by
    apply Subtype.ext
    ext x
    change embedExponent (· ∉ S) b.val x.val = b.val x
    exact embedExponent_apply (· ∉ S) b.val _ x.property
  right_inv b := Subtype.ext (Subtype.ext
    (embedExponent_subtypeDomain _ _ (fun x hx => b.property x (not_not.mp hx))))

/-- Restricting the alphabet implements deletion of monomial letters in the weight polynomial. -/
theorem translationQuotientWeight_allowed (S : Set (TranslationAlphabet a t))
    (G : Set (TranslationAlphabet a t →₀ ℕ)) (v : ℕ) :
    translationQuotientWeight S G v =
      ∑ b : DegreeExponent {m : TranslationAlphabet a t // m ∉ S} v,
        if ∃ d ∈ G, d ≤ embedExponent (· ∉ S) b.val then 0
        else monomial (b.val.sum fun c k => k • translationTailExponent c.val) 1 := by
  let e := allowedExponentEquiv S v
  let W (b : TranslationOuterDegree a t v) : P t :=
    if ∃ d ∈ G, d ≤ b.val then 0 else monomial (translationWeightExponent b.val) 1
  calc
    _ = ∑ b ∈ univ.filter (fun b : TranslationOuterDegree a t v => translationAllowedExponent S b.val), W b := by
      unfold translationQuotientWeight
      rw [sum_filter]
      apply sum_congr rfl
      intro b _
      by_cases hb : translationAllowedExponent S b.val <;> by_cases hg : ∃ d ∈ G, d ≤ b.val
      all_goals simp only [W,hb,hg,ite_true,ite_false,not_true_eq_false,not_false_eq_true,and_true,and_false]
      all_goals rfl
    _ = ∑ b : {b : TranslationOuterDegree a t v // translationAllowedExponent S b.val}, W b.val := by
      exact sum_subtype (p := fun b : TranslationOuterDegree a t v => translationAllowedExponent S b.val)
        _ (fun x => by simp) W
    _ = _ := by
      apply Fintype.sum_equiv e.symm
      intro b
      let y := e.symm b
      have he : (e y).val.val = b.val.val := congrArg (fun z => z.val.val) (e.apply_symm_apply b)
      change embedExponent (· ∉ S) y.val = b.val.val at he
      change W b.val = if ∃ d ∈ G, d ≤ embedExponent (· ∉ S) y.val then 0
        else monomial (y.val.sum fun c k => k • translationTailExponent c.val) 1
      rw [← translationWeightExponent_embed,he]

theorem translationQuotientWeight_noIdeal (S : Set (TranslationAlphabet a t)) (v : ℕ) :
    translationQuotientWeight S ∅ v =
      completeWeight (fun c : {m : TranslationAlphabet a t // m ∉ S} =>
        (monomial (translationTailExponent c.val) 1 : P t)) v := by
  rw [translationQuotientWeight_allowed,completeWeight_monomial_eq_degreeExponent]
  simp

private theorem translationForbidden_univ_iff (ha : 0 < a) (b : TranslationAlphabet a t) :
    b ∉ translationForbidden a ha (univ : Finset (Fin t)) ↔ 2 ≤ (translationTailExponent b).degree := by
  simp only [translationForbidden,coe_univ,Set.mem_insert_iff,Set.mem_image,Set.mem_univ,true_and,
    not_or,← translationTailExponent_degree_zero_iff]
  rw [show (∃ i : Fin t, translationSingleLetter a i ha = b) ↔
      (translationTailExponent b).degree = 1 from
    ⟨fun ⟨i,hi⟩ => (translationTailExponent_degree_one_iff ha b).2 ⟨i,hi.symm⟩,
      fun h => ((translationTailExponent_degree_one_iff ha b).1 h).imp (fun _ h => h.symm)⟩]
  omega

/-- In the quotient by the head and all singleton letters, the weight polynomial
is the actual nonsingleton complete series in the fixed outer degree. -/
theorem translationQuotientWeight_nonsingleton (ha : 0 < a) (v : ℕ) :
    translationQuotientWeight (translationForbidden a ha (univ : Finset (Fin t))) ∅ v =
      PowerSeries.coeff v (nonSingletons t a) := by
  rw [translationQuotientWeight_noIdeal,nonSingletons_eq_completeSeries]
  let S := translationForbidden a ha (univ : Finset (Fin t))
  let E := translationTailAlphabet a t
  let e : {b : TranslationAlphabet a t // b ∉ S} ≃ PartIndex t 2 a :=
    { toFun := fun b => ⟨(E b.val).val,(translationForbidden_univ_iff ha b.val).1 b.property,
        (E b.val).property.2⟩
      invFun := fun p => ⟨E.symm ⟨p.val,Nat.zero_le _,p.property.2⟩,by
        apply (translationForbidden_univ_iff ha _).2
        change 2 ≤ (E (E.symm ⟨p.val,Nat.zero_le _,p.property.2⟩)).val.degree
        rw [Equiv.apply_symm_apply]
        exact p.property.1⟩
      left_inv := fun b => Subtype.ext (E.symm_apply_apply b.val)
      right_inv := fun p => Subtype.ext (show (E (E.symm ⟨p.val,Nat.zero_le _,p.property.2⟩)).val = p.val from
        congrArg Subtype.val (E.apply_symm_apply ⟨p.val,Nat.zero_le _,p.property.2⟩)) }
  exact completeWeight_equiv e (fun p => (monomial p.val 1 : P t)) v

end
end Foulkes.FixedScale.Parts
