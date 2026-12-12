import Foulkes.Transition.ActiveShell.Insertion

namespace Foulkes.FixedScale.Transition.ActiveLocal

open Finset Foulkes.Finite Real Spatial ActiveShell
open scoped Classical
noncomputable section

variable {r a b : ℕ}

def coordinateAtom (f : Fin (r+2) → ℕ) (hf : ∑ i, f i ≤ b) : Atom (r+2) b :=
  Box.Rectangle.complete f hf

@[simp] theorem part_coordinateAtom (f : Fin (r+2) → ℕ) (hf : ∑ i, f i ≤ b) :
    part (coordinateAtom f hf) = f := rfl

private theorem degree_le_cap (α : Atom (r+2) b) : degree α ≤ b :=
  (Nat.le_add_left _ _).trans (part_total α).le

private theorem part_eq_zero_of_degree_eq_zero (α : Atom (r+2) b) (h : degree α = 0) : part α = 0 := by
  funext i
  exact Nat.eq_zero_of_le_zero
    ((single_le_sum (s:=univ) (f:=part α) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq h)

private theorem part_eq_single_of_degree_eq_one (α : Atom (r+2) b) (h : degree α = 1) :
    ∃ i, part α = Pi.single i 1 := by
  have he : ∃ i, 0 < part α i := by
    by_contra! hz
    have he : ∑ i, part α i = 0 := sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hz i)
    exact Nat.zero_ne_one (he.symm.trans h)
  obtain ⟨i,hi⟩ := he
  refine ⟨i,?_⟩
  funext j
  by_cases hj : j = i
  · subst j
    have hu := single_le_sum (s:=univ) (f:=part α) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [show ∑ j, part α j = 1 from h] at hu
    simp only [Pi.single_eq_same]
    omega
  have hu := single_le_sum (s:=univ.erase i) (f:=part α) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨hj,mem_univ j⟩)
  have ht := (sum_erase_add univ (part α) (mem_univ i)).trans h
  rw [Pi.single_eq_of_ne hj]
  omega

theorem prod_split_atoms {C : Type*} [CommMonoid C] (ha : 1 ≤ a) (hab : a ≤ b)
    (f : (Fin (r+2) → ℕ) → C) :
    (∏ α : Atom (r+2) b, f (part α)) =
      (∏ α ∈ parts (r+2) a 2, f (part α)) * f 0 *
      (∏ i : Fin (r+2), f (Pi.single i 1)) * (∏ α ∈ added (r+2) a b, f (part α)) := by
  let S := (univ : Finset (Atom (r+2) b)).filter (fun α => degree α ≤ a)
  have hS : (∏ α ∈ S.filter (fun α => 2 ≤ degree α), f (part α)) =
      ∏ α ∈ parts (r+2) a 2, f (part α) := by
    symm
    refine prod_bij (fun α _ => coordinateAtom (part α) ((degree_le_cap α).trans hab))
      ?_ ?_ ?_ (fun _ _ => rfl)
    · intro α hα
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,degree_le_cap α⟩,(mem_filter.mp hα).2⟩
    · intro α _ β _ h
      exact part_injective (congrArg (fun α : Atom (r+2) b => part α) h)
    · intro β hβ
      obtain ⟨hba,hb₂⟩ := mem_filter.mp hβ
      let α := coordinateAtom (part β) (mem_filter.mp hba).2
      exact ⟨α,mem_filter.mpr ⟨mem_univ _,hb₂⟩,part_injective rfl⟩
  let zeroAtom : Atom (r+2) b := coordinateAtom 0 (by simp)
  let singletonAtom (i : Fin (r+2)) : Atom (r+2) b :=
    coordinateAtom (Pi.single i 1) (by simpa using ha.trans hab)
  have hzero : S.filter (fun α => degree α = 0) = {zeroAtom} := by
    ext α
    simp only [S,mem_filter,mem_univ,true_and,mem_singleton]
    refine ⟨fun h => part_injective (part_eq_zero_of_degree_eq_zero α h.2),?_⟩
    rintro rfl
    simp [zeroAtom,degree]
  have hone : (∏ α ∈ S.filter (fun α => degree α = 1), f (part α)) =
      ∏ i : Fin (r+2), f (Pi.single i 1) := by
    symm
    refine prod_bij (fun i _ => singletonAtom i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _
      simp only [S,mem_filter,mem_univ,true_and]
      simp [singletonAtom,degree,ha]
    · intro i _ j _ hij
      by_contra! h
      have he := congrArg (fun α => part α i) hij
      simp [singletonAtom,Pi.single_eq_of_ne h] at he
    · intro α hα
      obtain ⟨i,hi⟩ := part_eq_single_of_degree_eq_one α (mem_filter.mp hα).2
      exact ⟨i,mem_univ _,part_injective hi.symm⟩
  have hlow : S.filter (fun α => ¬2 ≤ degree α) =
      S.filter (fun α => degree α = 0) ∪ S.filter (fun α => degree α = 1) := by
    ext α
    simp only [mem_filter,mem_union]
    rw [show (¬2 ≤ degree α) ↔ degree α = 0 ∨ degree α = 1 by omega]
    tauto
  have hdisj : Disjoint (S.filter (fun α => degree α = 0)) (S.filter (fun α => degree α = 1)) := by
    refine disjoint_left.mpr fun α h₀ h₁ => ?_
    have := (mem_filter.mp h₀).2
    have := (mem_filter.mp h₁).2
    omega
  have hadd : (univ : Finset (Atom (r+2) b)).filter (fun α => ¬degree α ≤ a) =
      added (r+2) a b := by simp [added,not_le]
  rw [← prod_filter_mul_prod_filter_not univ (fun α : Atom (r+2) b => degree α ≤ a),hadd]
  change (∏ α ∈ S, f (part α))*_ = _
  rw [← prod_filter_mul_prod_filter_not S (fun α => 2 ≤ degree α),hS,hlow,
    prod_union hdisj,hzero,prod_singleton,hone]
  change _ * (f 0 * _) * _ = _
  simp only [mul_assoc]

end
end Foulkes.FixedScale.Transition.ActiveLocal
