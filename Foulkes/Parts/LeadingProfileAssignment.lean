import Foulkes.Parts.LeadingProfiles
import Foulkes.Parts.LeadingRowLift

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite OAI.Problem346.FiniteCharacter

noncomputable section

variable {t B d : ℕ}

private def sigmaContentFibreEquiv {C : Type*} (k : C → ℕ) (j : C) :
    {p : Σ c, Fin (k c) // p.1 = j} ≃ Fin (k j) where
  toFun p := p.property ▸ p.val.2
  invFun p := ⟨⟨j,p⟩,rfl⟩
  left_inv := by rintro ⟨⟨i,p⟩,h⟩; cases h; rfl
  right_inv _ := rfl

theorem exists_word_of_counts {C : Type} [Fintype C] (s : ℕ) (k : C → ℕ) (h : (∑ j, k j) = s) :
    ∃ u : Fin s → C, ∀ j, colouringContent u j = k j := by
  let S := Σ j : C, Fin (k j)
  let e : Fin s ≃ S := Fintype.equivOfCardEq (by simp [S, h])
  refine ⟨fun i => (e i).1, fun j => ?_⟩
  exact (Nat.card_congr ((e.subtypeEquiv (fun _ => Iff.rfl)).trans (sigmaContentFibreEquiv k j))).trans (by simp)

def leadingPartTag (m : PartIndex t 2 B) : Fin (B - 1) :=
  ⟨m.val.degree - 2, by have := m.property; omega⟩

theorem leadingPartTag_degree (m : PartIndex t 2 B) :
    (leadingPartTag m).val + 2 = m.val.degree :=
  Nat.sub_add_cancel m.property.1

private abbrev PartsOfTag (t : ℕ) {B : ℕ} (j : Fin (B - 1)) :=
  {m : PartIndex t 2 B // leadingPartTag m = j}

private def leadingProfileOfExponent (e : PartIndex t 2 B →₀ ℕ) (he : e.degree ≤ B) : LeadingProfile B :=
  fun j => ⟨∑ m : PartsOfTag t j, e m.val, by
    have hh := Fintype.sum_subtype_add_sum_subtype (fun m : PartIndex t 2 B => leadingPartTag m = j) (fun m => e m)
    rw [← Finsupp.degree_eq_sum] at hh
    exact Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans (hh.le.trans he))⟩

def leadingProfileLetter (d B : ℕ) : ProfileAlphabet t (leadingProfileWidths d B) → LeadingRowSource t B
  | ⟨none,m⟩ => monomial (stripExponent m.val) 1
  | ⟨some j,m⟩ => C (X (⟨stripExponent m.val, by
      rw [Finsupp.degree_eq_sum]
      simp only [stripExponent_apply, (mem_piAntidiag.1 m.property).1]
      have h := j.isLt
      change 2 ≤ j.val + 2 ∧ j.val + 2 ≤ B
      omega⟩ : PartIndex t 2 B))

/-- Forget the size tags, multiplying the distinguished row monomial in its own variables. -/
def leadingProfileSpecialization (d B : ℕ) : ProfilePolynomial t (leadingProfileWidths d B) →ₐ[ℂ] LeadingRowSource t B :=
  aeval (leadingProfileLetter d B)

private theorem prod_by_content {R C I : Type} [CommMonoid R] [Fintype C] [Fintype I]
    (u : I → C) (f : C → R) : (∏ i, f (u i)) = ∏ c, f c ^ colouringContent u c := by
  rw [← Fintype.prod_fiberwise u (fun i => f (u i))]
  apply prod_congr rfl
  intro j _
  have h (p : {p : I // u p = j}) : f (u p.val) = f j := congrArg f p.property
  simp only [h, prod_const, card_univ, colouringContent, Nat.card_eq_fintype_card]

/-- A pure formal leading monomial comes from one profiled word. -/
theorem leadingProfileSpecialization_exists_word (α : Fin t →₀ ℕ) (ha : α.degree = d)
    (e : PartIndex t 2 B →₀ ℕ) (he : e.degree ≤ B) :
    ∃ c : LeadingProfile B,
      ∃ w : PositionColourings (ProfileSlots (leadingProfileCounts c) (leadingProfileWidths d B)) (Fin t),
        leadingProfileSpecialization d B (profileMonomial w) = monomial α (monomial e 1) := by
  let c := leadingProfileOfExponent e he
  obtain ⟨u, hu⟩ := exists_word_of_counts d (fun j => α j) ((Finsupp.degree_eq_sum α).symm.trans ha)
  have ex (j : Fin (B - 1)) : ∃ v : Fin (c j).val → PartsOfTag t j,
      ∀ m, colouringContent v m = e m.val :=
    exists_word_of_counts _ _ rfl
  choose part hpart using ex
  have eWord (j : Fin (B - 1)) (i : Fin (c j).val) :
      ∃ v : Fin (j.val + 2) → Fin t, ∀ k, colouringContent v k = (part j i).val.val k := by
    apply exists_word_of_counts
    rw [← Finsupp.degree_eq_sum, ← leadingPartTag_degree (part j i).val, (part j i).property]
  choose v hv using eWord
  let row (j : LeadingProfileTag B) : Fin (leadingProfileCounts c j) × Fin (leadingProfileWidths d B j) → Fin t :=
    match j with
    | none => fun q => u q.2
    | some j => fun q => v j q.1 q.2
  let word : PositionColourings (ProfileSlots (leadingProfileCounts c) (leadingProfileWidths d B)) (Fin t) :=
    fun p => row p.1 p.2
  refine ⟨c,word,?_⟩
  simp only [leadingProfileSpecialization, profileMonomial, Fintype.prod_option, map_mul, map_prod, aeval_X]
  change (∏ i : Fin 1, monomial (stripExponent (localExponent u).val) 1) *
      ∏ j : Fin (B - 1), ∏ i : Fin (c j).val, leadingProfileLetter d B ⟨some j,localExponent (v j i)⟩ = _
  have hu' : stripExponent (localExponent u).val = α := by
    ext k
    exact hu k
  rw [Fin.prod_univ_one, hu']
  have hletter (j : Fin (B - 1)) (i : Fin (c j).val) :
      leadingProfileLetter d B ⟨some j,localExponent (v j i)⟩ = C (X (part j i).val) := by
    change C (X (⟨stripExponent (localExponent (v j i)).val, _⟩ : PartIndex t 2 B)) = _
    congr 2
    apply Subtype.ext
    ext k
    exact hv j i k
  simp_rw [hletter, ← map_prod]
  have hterm (j : Fin (B - 1)) : (∏ i : Fin (c j).val, (X (part j i).val : MvPolynomial (PartIndex t 2 B) ℂ)) =
      ∏ m : PartsOfTag t j, X m.val ^ e m.val := by
    rw [prod_by_content (part j) (fun m => X m.val)]
    simp only [hpart]
  simp_rw [hterm]
  have hsplit : (∏ j : Fin (B - 1), ∏ m : PartsOfTag t j,
      (X m.val : MvPolynomial (PartIndex t 2 B) ℂ) ^ e m.val) = monomial e 1 := by
    rw [← Fintype.prod_sigma (f := fun p : Σ j : Fin (B - 1), PartsOfTag t j =>
      (X p.2.val : MvPolynomial (PartIndex t 2 B) ℂ) ^ e p.2.val)]
    let E := Equiv.sigmaFiberEquiv (leadingPartTag : PartIndex t 2 B → Fin (B - 1))
    calc
      _ = ∏ m : PartIndex t 2 B, (X m : MvPolynomial (PartIndex t 2 B) ℂ) ^ e m :=
        Fintype.prod_equiv E (fun p => X p.2.val ^ e p.2.val) (fun m => X m ^ e m) (fun _ => rfl)
      _ = _ := by
        rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [hsplit, mul_comm, C_mul_monomial, mul_one]

end
end Foulkes.FixedScale.Parts
