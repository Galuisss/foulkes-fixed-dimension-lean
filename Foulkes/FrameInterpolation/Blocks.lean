module

public import Foulkes.FrameInterpolation.Disjointness
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Dvd

@[expose] public section

open scoped BigOperators
open Finset Matrix

namespace Foulkes.FrameInterpolation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {m : ι → ℕ} {c p : ℕ}

/-- Degree-(c) exponents of monomials in the truncated polynomial ring. -/
abbrev BoxDegree (m : ι → ℕ) (c : ℕ) := {α : ∀ i, Fin (m i + 1) // ∑ i, (α i : ℕ) = c}

/-- The subset of the (i)-th block selected by a set of slots. -/
def blockPart (s : Finset (Σ i, Fin (m i))) (i : ι) : Finset (Fin (m i)) :=
  univ.filter fun j => Sigma.mk i j ∈ s

omit [Fintype ι] in
@[simp] theorem mem_blockPart {s : Finset (Σ i, Fin (m i))} {i : ι} {j : Fin (m i)} :
    j ∈ blockPart s i ↔ Sigma.mk i j ∈ s := by
  simp [blockPart]

@[simp] theorem sigma_blockPart (s : Finset (Σ i, Fin (m i))) :
    univ.sigma (blockPart s) = s := by
  ext ⟨i, j⟩
  simp

@[simp] theorem blockPart_sigma (s : ∀ i, Finset (Fin (m i))) (i : ι) :
    blockPart (univ.sigma s) i = s i := by
  ext j
  simp

omit [Fintype ι] in
theorem card_blockPart_le (s : Finset (Σ i, Fin (m i))) (i : ι) :
    (blockPart s i).card ≤ m i := by
  simpa using card_le_card (subset_univ (blockPart s i))

theorem sum_card_blockPart (s : Finset (Σ i, Fin (m i))) :
    ∑ i, (blockPart s i).card = s.card := by
  rw [← card_sigma, sigma_blockPart]

/-- Count the selected slots in each block. -/
def blockProfile (s : SizedSubsets (Σ i, Fin (m i)) c) : BoxDegree m c :=
  ⟨fun i => ⟨(blockPart s.val i).card, Nat.lt_succ_of_le (card_blockPart_le s.val i)⟩,
    (sum_card_blockPart s.val).trans s.property⟩

theorem blockProfile_surjective (m : ι → ℕ) (c : ℕ) :
    Function.Surjective (blockProfile (m := m) (c := c)) := by
  intro α
  have hex (i : ι) : ∃ s : Finset (Fin (m i)), s.card = (α.val i : ℕ) := by
    obtain ⟨s, _, hs⟩ := exists_subset_card_eq
      (s := (univ : Finset (Fin (m i))))
      (n := (α.val i : ℕ)) (by simpa using Nat.le_of_lt_succ (α.val i).is_lt)
    exact ⟨s, hs⟩
  choose s hs using hex
  have hcard : (univ.sigma s).card = c := by
    rw [card_sigma]
    simpa only [hs] using α.property
  refine ⟨⟨univ.sigma s, hcard⟩, Subtype.ext (funext fun i => Fin.ext ?_)⟩
  simpa [blockProfile] using hs i

omit [Fintype ι] in
theorem disjoint_iff_blockPart {s t : Finset (Σ i, Fin (m i))} :
    Disjoint s t ↔ ∀ i, Disjoint (blockPart s i) (blockPart t i) := by
  simp only [Finset.disjoint_left, mem_blockPart]
  constructor
  · intro h i j
    exact h (a := Sigma.mk i j)
  · rintro h ⟨i, j⟩
    exact h i (a := j)

/-- There are (prod_i inom{m_i-alpha_i}{eta_i}) disjoint subsets in the
profile (eta) from a fixed subset of profile (alpha). -/
theorem card_disjoint_profile (s : SizedSubsets (Σ i, Fin (m i)) c)
    (β : BoxDegree m c) :
    (univ.filter fun t : SizedSubsets (Σ i, Fin (m i)) c =>
        blockProfile t = β ∧ Disjoint s.val t.val).card =
      ∏ i, (m i - (blockProfile s).val i).choose (β.val i) := by
  classical
  let allowed := fun i => ((univ : Finset (Fin (m i))) \ blockPart s.val i).powersetCard (β.val i)
  calc
    _ = (Fintype.piFinset allowed).card := by
      apply card_bij (fun t _ => blockPart t.val)
      · intro t ht
        have ⟨hp, hd⟩ := (mem_filter.1 ht).2
        rw [Fintype.mem_piFinset]
        intro i
        apply mem_powersetCard.2
        refine ⟨?_, congrArg (fun α : BoxDegree m c => (α.val i : ℕ)) hp⟩
        intro j hj
        exact mem_sdiff.2 ⟨mem_univ _, fun hs =>
          Finset.disjoint_left.1 (disjoint_iff_blockPart.1 hd i) hs hj⟩
      · intro t _ v _ hv
        exact Subtype.ext ((sigma_blockPart t.val).symm.trans
          ((congrArg (fun f => univ.sigma f) hv).trans (sigma_blockPart v.val)))
      · intro t ht
        have hp (i : ι) := mem_powersetCard.1 (Fintype.mem_piFinset.1 ht i)
        have hcard : (univ.sigma t).card = c := by
          rw [card_sigma]
          simpa only [fun i => (hp i).2] using β.property
        refine ⟨⟨univ.sigma t, hcard⟩, mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, ?_⟩
        · exact Subtype.ext (funext fun i => Fin.ext (by simpa [blockProfile] using (hp i).2))
        · apply disjoint_iff_blockPart.2
          intro i
          rw [blockPart_sigma, Finset.disjoint_left]
          exact fun j hsj htj => (mem_sdiff.1 ((hp i).1 htj)).2 hsj
        · exact funext (blockPart_sigma t)
    _ = _ := by
      simp [allowed, card_powersetCard, card_sdiff_of_subset (subset_univ _), blockProfile]

theorem exists_boxExtension {j : ℕ} (α : BoxDegree m j)
    (hj : j ≤ c) (hc : c ≤ ∑ i, m i) :
    ∃ β : BoxDegree m c, ∀ i, (α.val i : ℕ) ≤ β.val i := by
  obtain ⟨s, hs⟩ := blockProfile_surjective m j α
  have hcard : Fintype.card (Σ i, Fin (m i)) = ∑ i, m i := by simp
  have hle : c - j ≤ ((univ : Finset (Σ i, Fin (m i))) \ s.val).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard, s.property]
    omega
  obtain ⟨t, ht, htc⟩ := exists_subset_card_eq hle
  have hdisjoint : Disjoint s.val t := by
    rw [Finset.disjoint_left]
    exact fun x hs hxt => (mem_sdiff.1 (ht hxt)).2 hs
  have hcard' : (s.val ∪ t).card = c := by
    rw [card_union_of_disjoint hdisjoint, s.property, htc]
    omega
  refine ⟨blockProfile ⟨s.val ∪ t, hcard'⟩, ?_⟩
  intro i
  subst α
  change (blockPart s.val i).card ≤ (blockPart (s.val ∪ t) i).card
  apply card_le_card
  intro x hx
  exact mem_blockPart.2 (mem_union_left _ (mem_blockPart.1 hx))

end Foulkes.FrameInterpolation
