import Foulkes.Parts.ShortTail

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

noncomputable section

/-- Exponent tuples of bounded total degree. -/
abbrev PartIndex (t lo hi : ℕ) := {m : Fin t →₀ ℕ // lo ≤ m.degree ∧ m.degree ≤ hi}

private theorem apply_le_degree {t : ℕ} (m : Fin t →₀ ℕ) (i : Fin t) : m i ≤ m.degree := by
  rw [Finsupp.degree_eq_sum]
  exact single_le_sum (fun i _ => Nat.zero_le (m i)) (mem_univ i)

instance (t lo hi : ℕ) : Fintype (PartIndex t lo hi) :=
  Fintype.ofInjective (fun m : PartIndex t lo hi => fun i : Fin t =>
    (⟨m.val i, Nat.lt_succ_of_le ((apply_le_degree m.val i).trans m.property.2)⟩ : Fin (hi + 1)))
    (fun _ _ h => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i)))

variable {t a : ℕ}

private theorem nonemptyAlphabet_degree (β : NonemptyAlphabet t a) :
    (stripExponent β.2.val).degree = β.1.val + 1 := by
  simp only [Finsupp.degree_eq_sum, stripExponent_apply]
  exact (mem_piAntidiag.1 β.2.property).1

private def partIndexOfLetter (β : NonemptyAlphabet t a) : PartIndex (t + 1) 1 a :=
  ⟨stripExponent β.2.val, by
    rw [nonemptyAlphabet_degree]; exact ⟨by omega, β.1.isLt⟩⟩

def nonemptyAlphabetEquiv : NonemptyAlphabet t a ≃ PartIndex (t + 1) 1 a :=
  Equiv.ofBijective partIndexOfLetter (by
    constructor
    · rintro ⟨k,e⟩ ⟨l,f⟩ h
      have he : (stripExponent e.val).degree = (stripExponent f.val).degree :=
        congrArg (fun z : PartIndex (t + 1) 1 a => z.val.degree) h
      rw [nonemptyAlphabet_degree (⟨k,e⟩ : NonemptyAlphabet t a),
        nonemptyAlphabet_degree (⟨l,f⟩ : NonemptyAlphabet t a)] at he
      have hk : k = l := Fin.ext (Nat.add_right_cancel he)
      subst l
      have hef : e = f := Subtype.ext (stripExponent_inj.1 (congrArg Subtype.val h))
      rw [hef]
    · intro m
      let k : Fin a := ⟨m.val.degree - 1, by have := m.property; omega⟩
      have hk : k.val + 1 = m.val.degree := Nat.sub_add_cancel m.property.1
      refine ⟨⟨k,⟨(m.val : Fin (t + 1) → ℕ), mem_piAntidiag.2 ⟨?_,by simp⟩⟩⟩, ?_⟩
      · rw [hk, Finsupp.degree_eq_sum]
      · apply Subtype.ext
        ext i
        exact stripExponent_apply _ _)

@[simp] theorem nonemptyAlphabetEquiv_val (β : NonemptyAlphabet t a) :
    (nonemptyAlphabetEquiv β).val = stripExponent β.2.val := rfl

abbrev NonconstantIndex (t a : ℕ) :=
  {m : PartIndex (t + 1) 1 a // m.val ≠ Finsupp.single 0 1}

def nonconstantAlphabetEquiv (ha : 0 < a) : NonconstantParts t ha ≃ NonconstantIndex t a := by
  apply Equiv.subtypeEquiv (nonemptyAlphabetEquiv (t := t) (a := a))
  intro β
  have hp : (nonemptyAlphabetEquiv (pureFirstPart t ha)).val = Finsupp.single 0 1 := by
    ext i
    simp only [nonemptyAlphabetEquiv_val, stripExponent_apply, pureFirstPart, Finsupp.single_apply, eq_comm]
  rw [← hp]
  constructor
  · intro hn he
    exact hn (nonemptyAlphabetEquiv.injective (Subtype.ext he))
  · intro hn he
    exact hn (congrArg (fun z : NonemptyAlphabet t a => (nonemptyAlphabetEquiv z).val) he)

/-- The shifted letter associated with the original exponent tuple. -/
def shiftedPart (m : Fin (t + 1) →₀ ℕ) : P (t + 1) :=
  monomial (stripExponent (Fin.cons (m.degree - 1) (fun i : Fin t => m i.succ))) 1

theorem shiftedPart_eq_shiftedLetter (β : NonemptyAlphabet t a) :
    shiftedPart (nonemptyAlphabetEquiv β).val = shiftedLetter β := by
  simp only [shiftedPart, nonemptyAlphabetEquiv_val, nonemptyAlphabet_degree, Nat.add_sub_cancel,
    stripExponent_apply, shiftedLetter]

private def shiftedInl (ha : 0 < a) (m : PartIndex (t + 1) 1 (a - 1)) : NonconstantIndex t a := by
  let e := m.val + Finsupp.single 0 1
  have he : e.degree = m.val.degree + 1 := by simp [e]
  refine ⟨⟨e, ?_⟩, ?_⟩
  · rw [he]; have := m.property; omega
  · intro h
    have hh := congrArg Finsupp.degree h
    rw [he, Finsupp.degree_single] at hh
    have := m.property.1
    omega

private def shiftedInr (m : PartIndex t 1 a) : NonconstantIndex t a := by
  let e := Finsupp.mapDomain Fin.succ m.val
  refine ⟨⟨e, by simpa only [e, Finsupp.degree_mapDomain] using m.property⟩, ?_⟩
  intro h
  have hh := congrArg (fun z : Fin (t + 1) →₀ ℕ => z 0) h
  change Finsupp.mapDomain (Fin.succ : Fin t → Fin (t + 1)) m.val 0 = _ at hh
  rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), Finsupp.single_eq_same] at hh
  exact zero_ne_one hh

/-- A part containing the first letter loses one occurrence of that letter.
Parts omitting it retain precisely their tail tuple. -/
def splitPartIndex (ha : 0 < a) : PartIndex (t + 1) 1 (a - 1) ⊕ PartIndex t 1 a ≃ NonconstantIndex t a :=
  Equiv.ofBijective (Sum.elim (shiftedInl (t := t) ha) (shiftedInr (t := t) (a := a))) (by
    constructor
    · intro p q h
      have he := congrArg (fun z : NonconstantIndex t a => z.val.val) h
      rcases p with p | p <;> rcases q with q | q
      · exact congrArg Sum.inl (Subtype.ext (add_right_cancel he))
      · change p.val + Finsupp.single 0 1 = Finsupp.mapDomain (Fin.succ : Fin t → Fin (t + 1)) q.val at he
        have hh := congrArg (fun z : Fin (t + 1) →₀ ℕ => z 0) he
        rw [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at hh
        omega
      · change Finsupp.mapDomain (Fin.succ : Fin t → Fin (t + 1)) p.val = q.val + Finsupp.single 0 1 at he
        have hh := congrArg (fun z : Fin (t + 1) →₀ ℕ => z 0) he.symm
        rw [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at hh
        omega
      · exact congrArg Sum.inr (Subtype.ext (Finsupp.mapDomain_injective (Fin.succ_injective t) he))
    · intro z
      let e := z.val.val
      by_cases h : e 0 = 0
      · let m := stripExponent (fun i : Fin t => e i.succ)
        have he : Finsupp.mapDomain Fin.succ m = e := by
          ext i
          cases i using Fin.cases with
          | zero => rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), h]
          | succ i => rw [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective t)]; rfl
        have hdeg := congrArg Finsupp.degree he
        rw [Finsupp.degree_mapDomain] at hdeg
        have hm : 1 ≤ m.degree ∧ m.degree ≤ a := hdeg.symm ▸ z.val.property
        exact ⟨.inr ⟨m, hm⟩, Subtype.ext (Subtype.ext he)⟩
      · let m := e - Finsupp.single 0 1
        have hle : Finsupp.single 0 1 ≤ e := by
          intro i
          by_cases hi : i = 0
          · subst i; simpa using Nat.one_le_iff_ne_zero.2 h
          · simp [Finsupp.single_eq_of_ne hi]
        have he : m + Finsupp.single 0 1 = e := tsub_add_cancel_of_le hle
        have hdeg := congrArg Finsupp.degree he
        rw [map_add, Finsupp.degree_single] at hdeg
        have hp : 0 < m.degree := by
          by_contra! hz
          have hm : m = 0 := ((Finsupp.degree_eq_zero_iff m).1 (Nat.eq_zero_of_le_zero hz))
          rw [hm, zero_add] at he
          exact z.property he.symm
        have hmax := z.val.property.2
        change e.degree ≤ a at hmax
        exact ⟨.inl ⟨m, ⟨hp, by omega⟩⟩, Subtype.ext (Subtype.ext he)⟩)

theorem shiftedPart_inl (ha : 0 < a) (m : PartIndex (t + 1) 1 (a - 1)) :
    shiftedPart ((splitPartIndex ha) (.inl m)).val.val = radialRegrade t (monomial m.val 1) := by
  have he : ((splitPartIndex (t := t) ha) (.inl m)).val.val = m.val + Finsupp.single 0 1 := rfl
  rw [he, shiftedPart, radialRegrade_monomial m.val 1]
  simp [radialExponent]

def shiftedTailPart (m : Fin t →₀ ℕ) : P (t + 1) :=
  monomial (stripExponent (Fin.cons (m.degree - 1) (fun i : Fin t => m i))) 1

theorem shiftedPart_inr (ha : 0 < a) (m : PartIndex t 1 a) :
    shiftedPart ((splitPartIndex ha) (.inr m)).val.val = shiftedTailPart m.val := by
  change shiftedPart (Finsupp.mapDomain Fin.succ m.val) = _
  simp only [shiftedPart, shiftedTailPart, Finsupp.degree_mapDomain,
    Finsupp.mapDomain_apply_of_injective (Fin.succ_injective t)]

/-- The finite shifted product, decomposed by whether a part contains the first letter. -/
theorem geomProduct_split (ha : 0 < a) (N : ℕ) :
    (∏ β : NonconstantParts t ha, geomPrefix N (shiftedLetter β.val)) =
      (∏ m : PartIndex (t + 1) 1 (a - 1), geomPrefix N (radialRegrade t (monomial m.val 1))) *
      (∏ m : PartIndex t 1 a, geomPrefix N (shiftedTailPart m.val)) := by
  have h₁ (β : NonconstantParts t ha) :
      geomPrefix N (shiftedLetter β.val) =
        geomPrefix N (shiftedPart ((nonconstantAlphabetEquiv ha) β).val.val) := by
    rw [show ((nonconstantAlphabetEquiv ha) β).val = nonemptyAlphabetEquiv β.val from rfl,
      shiftedPart_eq_shiftedLetter]
  rw [Fintype.prod_equiv (nonconstantAlphabetEquiv ha) _
    (fun m : NonconstantIndex t a => geomPrefix N (shiftedPart m.val.val)) h₁]
  rw [← Equiv.prod_comp (splitPartIndex ha) (fun m => geomPrefix N (shiftedPart m.val.val)),
    Fintype.prod_sum_type]
  simp only [shiftedPart_inl, shiftedPart_inr]

end
end Foulkes.FixedScale.Parts
