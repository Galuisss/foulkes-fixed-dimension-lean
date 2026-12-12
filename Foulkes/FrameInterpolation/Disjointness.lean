module

public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Matrix.Mul

@[expose] public section

open scoped BigOperators
open Finset

namespace Foulkes.FrameInterpolation

/-- The (c)-element subsets of a finite set of slots. -/
abbrev SizedSubsets (σ : Type*) (c : ℕ) := {s : Finset σ // s.card = c}

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem card_filter_subset (c : ℕ) (s : Finset σ) :
    (univ.filter fun t : SizedSubsets σ c => t.val ⊆ s).card = s.card.choose c := by
  rw [← card_powersetCard]
  apply card_bij (fun t _ => t.val)
  · intro t ht
    exact mem_powersetCard.2 ⟨(mem_filter.1 ht).2, t.property⟩
  · intro t _ r _ h
    exact Subtype.ext h
  · intro t ht
    have h := mem_powersetCard.1 ht
    exact ⟨⟨t, h.2⟩, mem_filter.2 ⟨mem_univ _, h.1⟩, rfl⟩

variable {p c : ℕ} [Fact p.Prime]

theorem choose_cast_eq_of_modEq {n k b : ℕ} (h : n ≡ b [MOD p])
    (hk : k < p) (hb : b < p) :
    (n.choose k : ZMod p) = b.choose k := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).2
  simpa [Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk,
    show n % p = b from (show n % p = b % p from h).trans (Nat.mod_eq_of_lt hb)] using
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p))

/-- The disjointness matrix on subsets with a fixed cardinality. -/
def disjointness (K : Type*) [Zero K] [One K] :
    Matrix (SizedSubsets σ c) (SizedSubsets σ c) K :=
  fun s t => if Disjoint s.val t.val then 1 else 0

/-- Counting common disjoint subsets shows that the disjointness matrix is an involution
when the total number of slots is congruent to twice the subset size. -/
theorem disjointness_mul_self (hc : c < p) (hsize : 2 * c ≤ Fintype.card σ)
    (hcong : Fintype.card σ ≡ 2 * c [MOD p]) :
    disjointness (σ := σ) (c := c) (ZMod p) *
      disjointness (σ := σ) (c := c) (ZMod p) = 1 := by
  classical
  ext s t
  have hcondition (v : SizedSubsets σ c) :
      Disjoint s.val v.val ∧ Disjoint v.val t.val ↔
        v.val ⊆ univ \ (s.val ∪ t.val) := by
    simp only [subset_iff, mem_sdiff, mem_univ, true_and, mem_union, not_or,
      Finset.disjoint_left]
    constructor
    · rintro ⟨hs, ht⟩ x hx
      exact ⟨fun h => hs h hx, ht hx⟩
    · intro h
      exact ⟨fun _ hs hv => (h hv).1 hs, fun _ hv ht => (h hv).2 ht⟩
  have hcount : ((univ \ (s.val ∪ t.val)).card : ℕ) =
      (Fintype.card σ - 2 * c) + (s.val ∩ t.val).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_union, s.property, t.property]
    have hle := card_le_card (inter_subset_left : s.val ∩ t.val ⊆ s.val)
    rw [s.property] at hle
    omega
  have hcast : ((univ \ (s.val ∪ t.val)).card : ZMod p) =
      ((s.val ∩ t.val).card : ZMod p) := by
    have htotal := (ZMod.natCast_eq_natCast_iff _ _ _).2 hcong
    rw [hcount, Nat.cast_add, Nat.cast_sub hsize, htotal, sub_self, zero_add]
  have hinter : (s.val ∩ t.val).card ≤ c := by
    simpa only [s.property] using card_le_card (inter_subset_left : s.val ∩ t.val ⊆ s.val)
  have hsum : (∑ v : SizedSubsets σ c,
      (if Disjoint s.val v.val then (1 : ZMod p) else 0) *
      (if Disjoint v.val t.val then 1 else 0)) =
      ((univ \ (s.val ∪ t.val)).card.choose c : ZMod p) := by
    calc
      _ = ∑ v : SizedSubsets σ c, if v.val ⊆ univ \ (s.val ∪ t.val) then (1 : ZMod p) else 0 := by
        apply sum_congr rfl
        intro v _
        simp only [← hcondition]
        by_cases h₁ : Disjoint s.val v.val <;> by_cases h₂ : Disjoint v.val t.val <;>
          simp [h₁, h₂]
      _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_filter_subset]
  change (∑ v, disjointness (ZMod p) s v * disjointness (ZMod p) v t) = _
  simp only [disjointness, hsum, Matrix.one_apply]
  rw [choose_cast_eq_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).1 hcast)
      hc (hinter.trans_lt hc)]
  split_ifs with h
  · subst t
    simp [s.property]
  · have hinter' : (s.val ∩ t.val).card < c := by
      by_contra! hn
      have hs : s.val ∩ t.val = s.val :=
        eq_of_subset_of_card_le inter_subset_left (by simpa only [s.property] using hn)
      have ht : s.val ∩ t.val = t.val :=
        eq_of_subset_of_card_le inter_subset_right (by simpa only [t.property] using hn)
      exact h (Subtype.ext (hs.symm.trans ht))
    simp [Nat.choose_eq_zero_of_lt hinter']

end Foulkes.FrameInterpolation
