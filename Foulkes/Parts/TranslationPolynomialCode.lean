import Foulkes.Parts.TranslationAlphabet
import Foulkes.Parts.WordLie

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {v a t : ℕ}

local instance : DecidableEq (Fin v × Fin a) := Classical.decEq _

abbrev TranslationGridWord (v a t : ℕ) := PositionColourings (Fin v × Fin a) (Fin (t + 1))

def translationGridRow (w : TranslationGridWord v a t) (r : Fin v) : TranslationAlphabet a t :=
  localExponent (fun p => w (r,p))

def translationGridMonomial (w : TranslationGridWord v a t) : TranslationPolynomial a t :=
  ∏ r, X (translationGridRow w r)

/-- The product of the row letters is the polynomial code of a word. -/
def translationGridCode : WordEuclidean (Fin v × Fin a) (t + 1) →ₗ[ℂ] TranslationPolynomial a t where
  toFun z := ∑ w : TranslationGridWord v a t, z w • translationGridMonomial w
  map_add' z y := by
    change (∑ w : TranslationGridWord v a t, (z w + y w) • translationGridMonomial w) = _
    simp only [add_smul, sum_add_distrib]
  map_smul' c z := by
    change (∑ w : TranslationGridWord v a t, (c * z w) • translationGridMonomial w) =
      c • ∑ w : TranslationGridWord v a t, z w • translationGridMonomial w
    simp only [mul_smul, smul_sum]

theorem translationGridCode_apply (z : WordEuclidean (Fin v × Fin a) (t + 1)) :
    translationGridCode z = ∑ w : TranslationGridWord v a t, z w • translationGridMonomial w := rfl

private theorem derivation_product {J A : Type*} [DecidableEq J] [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (s : Finset J) (f : J → A) :
    D (∏ j ∈ s, f j) = ∑ j ∈ s, (∏ k ∈ s.erase j, f k) * D (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul, sum_insert ha, erase_insert ha,
      mul_sum, add_comm]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hja : j ≠ a := fun he => ha (he ▸ hj)
    rw [erase_insert_of_ne hja.symm, prod_insert (fun h => ha (mem_erase.1 h).2), mul_assoc]

private theorem translationGridMonomial_update (w : TranslationGridWord v a t) (r : Fin v) (k : Fin a) :
    translationGridMonomial (Function.update w (r,k) 0) =
      (∏ j ∈ univ.erase r, X (translationGridRow w j)) *
        X (localExponent (Function.update (fun p : Fin a => w (r,p)) k 0)) := by
  unfold translationGridMonomial
  rw [← prod_erase_mul _ _ (mem_univ r)]
  congr 1
  · apply prod_congr rfl
    intro j hj
    unfold translationGridRow
    congr 2
    funext p
    exact Function.update_of_ne (fun h => (mem_erase.1 hj).1 (congrArg Prod.fst h)) _ _
  · unfold translationGridRow
    congr 2
    funext p
    by_cases hp : p = k
    · subst p
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun h => hp (congrArg Prod.snd h)), Function.update_of_ne hp]

set_option maxHeartbeats 700000 in
theorem translationDerivation_gridMonomial (i : Fin t) (w : TranslationGridWord v a t) :
    translationDerivation i (translationGridMonomial w) =
      ∑ p : Fin v × Fin a, if w p = i.succ then translationGridMonomial (Function.update w p 0) else 0 := by
  rw [translationGridMonomial, derivation_product]
  rw [Fintype.sum_prod_type (f := fun p : Fin v × Fin a =>
    if w p = i.succ then translationGridMonomial (Function.update w p 0) else 0)]
  apply sum_congr rfl
  intro r _
  let m := translationGridRow w r
  let A : TranslationPolynomial a t := ∏ j ∈ univ.erase r, X (translationGridRow w j)
  change A * translationDerivation i (X m) = _
  rw [translationDerivation_X]
  by_cases h : 0 < m.val i.succ
  · rw [dite_eq_left h]
    have he (k : Fin a) :
        (if w (r,k) = i.succ then translationGridMonomial (Function.update w (r,k) 0) else 0) =
          if w (r,k) = i.succ then A * X (translationAlphabetRaise i m h) else 0 := by
      by_cases hk : w (r,k) = i.succ
      · obtain ⟨h',hh⟩ := localExponent_update_head (u := fun p : Fin a => w (r,p)) hk
        rw [ite_eq_left hk, ite_eq_left hk, translationGridMonomial_update, hh]
        rfl
      · rw [ite_eq_right hk, ite_eq_right hk]
    simp_rw [he]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hm : (univ.filter (fun k : Fin a => w (r,k) = i.succ)).card = m.val i.succ := by
      change _ = colouringContent (fun k : Fin a => w (r,k)) i.succ
      rw [colouringContent, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hm, smul_eq_C_mul, C_eq_coe_nat]
    ring
  · rw [dite_eq_right h, mul_zero]
    symm
    apply sum_eq_zero
    intro k _
    have hk : w (r,k) ≠ i.succ := fun hk =>
      h (localExponent_update_head (u := fun p : Fin a => w (r,p)) hk).choose
    rw [ite_eq_right hk]

private theorem translationGridCode_wordLieSlot (p : Fin v × Fin a) (i : Fin t)
    (z : WordEuclidean (Fin v × Fin a) (t + 1)) :
    translationGridCode (wordLieSlot p 0 i.succ z) =
      ∑ w : TranslationGridWord v a t,
        if w p = i.succ then z w • translationGridMonomial (Function.update w p 0) else 0 := by
  rw [translationGridCode_apply, ← Equiv.sum_comp (wordLieSwap p 0 i.succ)
    (fun w => wordLieSlot p 0 i.succ z w • translationGridMonomial w)]
  apply sum_congr rfl
  intro w _
  change wordLieSlot p 0 i.succ z (wordLieSwap p 0 i.succ w) •
    translationGridMonomial (wordLieSwap p 0 i.succ w) = _
  rw [wordLieSwap_apply,wordLieSlot_apply,Function.update_self]
  by_cases hw : w p = i.succ
  · have hu : Function.update w p i.succ = w := by rw [← hw,Function.update_eq_self]
    rw [hw,Equiv.swap_apply_right,ite_eq_left rfl,ite_eq_left rfl,Function.update_idem,hu]
  · have hσ : Equiv.swap (0 : Fin (t + 1)) i.succ (w p) ≠ 0 := fun h =>
      hw ((Equiv.swap 0 i.succ).injective (h.trans (Equiv.swap_apply_right 0 i.succ).symm))
    rw [ite_eq_right hσ,ite_eq_right hw,zero_smul]

/-- Slotwise translations become the generator derivation on the actual row polynomial. -/
theorem translationGridCode_wordLie (i : Fin t) (z : WordEuclidean (Fin v × Fin a) (t + 1)) :
    translationGridCode (wordLie 0 i.succ z) = translationDerivation i (translationGridCode z) := by
  rw [wordLie, LinearMap.sum_apply, map_sum]
  simp only [translationGridCode_wordLieSlot]
  rw [sum_comm]
  rw [translationGridCode_apply, map_sum]
  apply sum_congr rfl
  intro w _
  change _ = (translationDerivation i).toLinearMap ((z w : ℂ) • translationGridMonomial w)
  rw [LinearMap.map_smul]
  change _ = (z w : ℂ) • translationDerivation i (translationGridMonomial w)
  rw [translationDerivation_gridMonomial,smul_sum]
  apply sum_congr rfl
  intro p _
  by_cases h : w p = i.succ <;> simp [h]

end
end Foulkes.FixedScale.Parts
