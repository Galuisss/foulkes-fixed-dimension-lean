import Foulkes.TauCeti.Combinatorics.Young.StandardTableau.Corner.Basic

open scoped BigOperators
open TauCeti

namespace Foulkes.FixedScale

/-- Successive corner removals from a Young diagram. -/
def BinaryRemovalPath : ℕ → _root_.YoungDiagram → Type
  | 0, _ => PUnit
  | p+1, μ => Σ c : {c : ℕ × ℕ // c ∈ _root_.YoungDiagram.corners μ},
      BinaryRemovalPath p (_root_.YoungDiagram.erase μ c.val)

noncomputable instance (p : ℕ) (μ : _root_.YoungDiagram) : Fintype (BinaryRemovalPath p μ) := by
  induction p generalizing μ with
  | zero => change Fintype PUnit; infer_instance
  | succ p ih =>
    change Fintype (Σ c : {c : ℕ × ℕ // c ∈ _root_.YoungDiagram.corners μ},
      BinaryRemovalPath p (_root_.YoungDiagram.erase μ c.val))
    letI (c : {c : ℕ × ℕ // c ∈ _root_.YoungDiagram.corners μ}) :
        Fintype (BinaryRemovalPath p (_root_.YoungDiagram.erase μ c.val)) := ih _
    infer_instance

def BinaryRemovalPath.endpoint : {p : ℕ} → {μ : _root_.YoungDiagram} →
    BinaryRemovalPath p μ → _root_.YoungDiagram
  | 0, μ, _ => μ
  | _+1, _, ⟨_, tail⟩ => endpoint tail

theorem youngDiagram_exists_corner_outside {ν μ : _root_.YoungDiagram} (hcard : ν.card < μ.card) :
    ∃ c, _root_.YoungDiagram.IsCorner μ c ∧ c ∉ ν := by
  let D := μ.cells \ ν.cells
  have hne : D.Nonempty := by
    apply Finset.sdiff_nonempty.mpr
    intro h
    have h' : μ.card ≤ ν.card := Finset.card_le_card h
    omega
  obtain ⟨c,hc,hmax⟩ := D.exists_max_image (fun d ↦ d.1+d.2) hne
  have hc' := Finset.mem_sdiff.mp hc
  have hr : (c.1,c.2+1) ∉ ν := fun h ↦ hc'.2 (ν.up_left_mem le_rfl (Nat.le_succ _) h)
  have hb : (c.1+1,c.2) ∉ ν := fun h ↦ hc'.2 (ν.up_left_mem (Nat.le_succ _) le_rfl h)
  refine ⟨c,⟨hc'.1,?_,?_⟩,hc'.2⟩
  · intro h
    have hm := hmax _ (Finset.mem_sdiff.mpr ⟨h,hr⟩)
    omega
  · intro h
    have hm := hmax _ (Finset.mem_sdiff.mpr ⟨h,hb⟩)
    omega

/-- Any contained diagram can be reached by exactly the difference in
size many corner removals. -/
theorem exists_binaryRemovalPath_endpoint {p : ℕ} {ν μ : _root_.YoungDiagram}
    (hνμ : ν ≤ μ) (hp : ν.card+p = μ.card) :
    ∃ C : BinaryRemovalPath p μ, C.endpoint = ν := by
  induction p generalizing μ with
  | zero =>
    refine ⟨PUnit.unit,?_⟩
    change μ = ν
    exact _root_.YoungDiagram.ext ((Finset.eq_of_subset_of_card_le hνμ (by simpa using hp.ge)).symm)
  | succ p ih =>
    obtain ⟨c,hc,hν⟩ := youngDiagram_exists_corner_outside (by omega : ν.card < μ.card)
    let ν' := _root_.YoungDiagram.erase μ c
    have hle : ν ≤ ν' := by
      intro d hd
      exact hc.mem_erase_iff.mpr ⟨hνμ hd,fun he ↦ hν (he ▸ hd)⟩
    have hcard : ν'.card+1 = μ.card := hc.card_erase
    obtain ⟨T,hT⟩ := ih hle (by omega)
    refine ⟨⟨⟨c,_root_.YoungDiagram.mem_corners.mpr hc⟩,T⟩,?_⟩
    exact hT

/-- The corner recurrence iterates with exact mass at every depth. -/
theorem binaryRemovalPath_sum_standardCount (μ : _root_.YoungDiagram) {p : ℕ} (hp : p ≤ μ.card) :
    (∑ C : BinaryRemovalPath p μ, standardCount C.endpoint) = standardCount μ := by
  induction p generalizing μ with
  | zero => change (∑ _ : PUnit, standardCount μ) = _; simp
  | succ p ih =>
    change (∑ C : Σ c : {c : ℕ × ℕ // c ∈ _root_.YoungDiagram.corners μ},
      BinaryRemovalPath p (_root_.YoungDiagram.erase μ c.val),
        standardCount C.2.endpoint) = _
    rw [Fintype.sum_sigma]
    have hc (c : {c : ℕ × ℕ // c ∈ _root_.YoungDiagram.corners μ}) :
        p ≤ (_root_.YoungDiagram.erase μ c.val).card := by
      have h := (_root_.YoungDiagram.mem_corners.mp c.property).card_erase
      omega
    simp_rw [ih _ (hc _)]
    exact (Finset.sum_coe_sort (_root_.YoungDiagram.corners μ)
      (fun c ↦ standardCount (_root_.YoungDiagram.erase μ c))).trans
      (standardCount_eq_sum_corners (by omega)).symm

/-- A finite family of distinct subdiagrams at a fixed depth has total
standard-tableau weight at most the weight of the original diagram. -/
theorem binary_standardCount_sum_subdiagrams_le {p : ℕ} {μ : _root_.YoungDiagram}
    (S : Finset _root_.YoungDiagram) (hS : ∀ ν ∈ S, ν ≤ μ ∧ ν.card+p = μ.card) :
    (∑ ν ∈ S, standardCount ν) ≤ standardCount μ := by
  by_cases hN : S.Nonempty
  · obtain ⟨ν,hν⟩ := hN
    have hp : p ≤ μ.card := by have hh := (hS ν hν).2; omega
    have hpaths (ν : ↥S) : ∃ C : BinaryRemovalPath p μ, C.endpoint = ν.val :=
      exists_binaryRemovalPath_endpoint (hS ν.val ν.property).1 (hS ν.val ν.property).2
    choose path hpath using hpaths
    let e : ↥S ↪ BinaryRemovalPath p μ := ⟨path,fun x y he ↦ Subtype.ext (by
      rw [← hpath x,← hpath y,he])⟩
    rw [← Finset.sum_coe_sort S]
    calc
      _ = ∑ C ∈ (Finset.univ : Finset ↥S).map e, standardCount C.endpoint := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl (fun x _ ↦ congrArg standardCount (hpath x).symm)
      _ ≤ ∑ C : BinaryRemovalPath p μ, standardCount C.endpoint :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
      _ = _ := binaryRemovalPath_sum_standardCount μ hp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hN,Finset.sum_empty]
    exact Nat.zero_le _

/-- The two-strip path weight bound, stated for any selected endpoints
of the two successive deletions. -/
theorem binary_standardCount_sum_two_steps_le {i j : ℕ} {μ : _root_.YoungDiagram}
    (S : Finset _root_.YoungDiagram) (T : _root_.YoungDiagram → Finset _root_.YoungDiagram)
    (hS : ∀ τ ∈ S, τ ≤ μ ∧ τ.card+j = μ.card)
    (hT : ∀ τ ∈ S, ∀ ν ∈ T τ, ν ≤ τ ∧ ν.card+i = τ.card) :
    (∑ τ ∈ S, ∑ ν ∈ T τ, standardCount ν) ≤ standardCount μ := by
  calc
    _ ≤ ∑ τ ∈ S, standardCount τ := Finset.sum_le_sum (fun τ hτ ↦
      binary_standardCount_sum_subdiagrams_le (T τ) (hT τ hτ))
    _ ≤ _ := binary_standardCount_sum_subdiagrams_le S hS

end Foulkes.FixedScale
