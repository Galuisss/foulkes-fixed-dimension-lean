import Foulkes.Highest.MarkedColumn
import Foulkes.Highest.MarkedNoCollisions
import Foulkes.Highest.MarkedRecolour
import Foulkes.MarkedBinary.HigherMarkers

namespace OAI.Problem346.FiniteCharacter.Highest

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.MarkedBinary

noncomputable section

private theorem schur_order_of_refinedChow {r a b q : ℕ} (l : Fin r → ℕ)
    (hl : Antitone l) (hs : ∑ i, l i = a * b)
    {π : FormLetter q → Fin r} {k : FormLetter q → ℕ} (h : ContentRefines π k l)
    (hchow : ∀ v : Words (Fin a × Fin b) l,
      v ∈ (space (Fin a × Fin b) l).toSubmodule →
      (∀ g : gridBlockGroup a b, Y (Fin a × Fin b) l g.val v = v) →
      aeval (formalCoefficients b q) (rowEquation k (refineWords h v)) = 0 →
        rowEquation k (refineWords h v) = 0) :
    schurMultiplicity a b l ≤ schurMultiplicity b a l := by
  apply schur_order_of_columnAverage_kernel l hl hs
  intro v hhigh hv hz
  let u := refineWords h v
  have hu (g : gridBlockGroup a b) : youngPermutationRep _ _ k g.val u = u := by
    rw [← refineWords_equivariant h, hv g]
  have hzero : columnAverage a b k u = 0 := by
    rw [← refineWords_columnAverage h, hz, map_zero]
  have hF := hchow v hhigh hv (rowEquation_restrict_zero_of_columnAverage_zero u hu hzero)
  apply refineWords_injective h
  rw [map_zero]
  by_contra hn
  exact rowEquation_ne_zero u hu hn hF

theorem schur_order_of_refined_squarefreeChow {r a b q : ℕ} (l : Fin r → ℕ)
    (hl : Antitone l) (hs : ∑ i, l i = a * b)
    {π : FormLetter q → Fin r} {k : FormLetter q → ℕ} (h : ContentRefines π k l)
    (hk : ∀ j : Fin q, k (.inr j) = 1) (hchow : SquarefreeDetection q a b) :
    schurMultiplicity a b l ≤ schurMultiplicity b a l := by
  apply schur_order_of_refinedChow l hl hs h
  intro v _ _ hz
  let u := refineWords h v
  apply hchow _ (rowEquation_homogeneous k u) (rowEquation_vars_degree k u) _ hz
  intro j
  rw [← hk j]
  exact rowEquation_marker_homogeneous k u j

private def binaryTailEquiv (r : ℕ) : FormLetter r ≃ Fin (r + 2) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 r))

@[simp] private theorem binaryTailEquiv_inr (r : ℕ) (i : Fin r) :
    binaryTailEquiv r (.inr i) = i.succ.succ := by
  apply Fin.ext
  simp [binaryTailEquiv, Nat.add_comm]
  omega

/-- Number of boxes below the first two rows. -/
def markedCount {r : ℕ} (l : Fin (r + 2) → ℕ) : ℕ := ∑ i : Fin r, l i.succ.succ

private def markerLabels {r : ℕ} (l : Fin (r + 2) → ℕ) :
    Fin (markedCount l) ≃ Σ i : Fin r, Fin (l i.succ.succ) :=
  (Fintype.equivFinOfCardEq (by simp only [Fintype.card_sigma, Fintype.card_fin, markedCount])).symm

private def markedMerge {r : ℕ} (l : Fin (r + 2) → ℕ) : FormLetter (markedCount l) → Fin (r + 2) :=
  binaryTailEquiv r ∘ Sum.map id (fun j => (markerLabels l j).1)

private def markedRefinement {r : ℕ} (l : Fin (r + 2) → ℕ) : FormLetter (markedCount l) → ℕ :=
  Sum.elim (fun i => l (binaryTailEquiv r (.inl i))) (fun _ => 1)

private theorem markedRefines {r : ℕ} (l : Fin (r + 2) → ℕ) :
    ContentRefines (markedMerge l) (markedRefinement l) l := by
  intro k
  obtain ⟨i | i, rfl⟩ := (binaryTailEquiv r).surjective k
  · rw [Fintype.sum_sum_type]
    simp only [markedMerge, markedRefinement, Function.comp_apply, Sum.map_inl, Sum.map_inr,
      id_eq, Equiv.apply_eq_iff_eq, Sum.inl.injEq, Sum.inr_ne_inl, Sum.elim_inl, ite_false,
      sum_const_zero, add_zero]
    simp
  · rw [Fintype.sum_sum_type]
    simp only [markedMerge, markedRefinement, Function.comp_apply, Sum.map_inl, Sum.map_inr,
      id_eq, Equiv.apply_eq_iff_eq, Sum.inl_ne_inr, ite_false, sum_const_zero, zero_add, Sum.inr.injEq,
      Sum.elim_inr]
    rw [← Equiv.sum_comp (markerLabels l).symm
      (fun j => if (markerLabels l j).1 = i then (1 : ℕ) else 0)]
    simp only [Equiv.apply_symm_apply]
    rw [Fintype.sum_sigma]
    have hs (j : Fin r) : (∑ _ : Fin (l j.succ.succ), if j = i then (1 : ℕ) else 0) =
        if j = i then l j.succ.succ else 0 := by
      by_cases h : j = i <;> simp [h]
    simp_rw [hs]
    simp

/-- The exact small-marked comparison follows from Chow detection in the
alphabet consisting of the first two letters and one letter per tail box. -/
theorem schur_order_of_squarefreeChow {r a b : ℕ} (l : Fin (r + 2) → ℕ)
    (hl : Antitone l) (hs : ∑ i, l i = a * b)
    (hchow : SquarefreeDetection (markedCount l) a b) :
    schurMultiplicity a b l ≤ schurMultiplicity b a l :=
  schur_order_of_refined_squarefreeChow l hl hs (markedRefines l) (fun _ => rfl) hchow

theorem schur_order_of_marker_base {r a b : ℕ} (l : Fin (r + 2) → ℕ)
    (hl : Antitone l) (hs : ∑ i, l i = a * b) (hb : a + markedCount l ≤ b)
    (base : ∀ q ≤ 2, ∀ a b, a + q ≤ b → SquarefreeDetection q a b) :
    schurMultiplicity a b l ≤ schurMultiplicity b a l :=
  schur_order_of_squarefreeChow l hl hs (all_marker_detection_of_base base _ _ _ hb)

/-- Chow detection for equations whose coordinate variables use at most one marked letter. -/
def SeparatedMarkerDetection (q a b : ℕ) : Prop :=
  ∀ F : Equation q, F.IsHomogeneous a → (∀ d ∈ F.vars, d.degree = b) →
    (∀ j, F.IsWeightedHomogeneous (coefficientMarkerWeight j) 1) →
    (∀ d ∈ F.vars, ∀ j k : Fin q, j ≠ k → d (.inr j) = 0 ∨ d (.inr k) = 0) →
    aeval (formalCoefficients b q) F = 0 → F = 0

private theorem markedMerge_singleton {r : ℕ} (l : Fin (r + 2) → ℕ)
    (hl : ∀ i : Fin r, l i.succ.succ ≤ 1) (j : Fin (markedCount l)) :
    l (markedMerge l (.inr j)) = 1 := by
  have hpos := (markerLabels l j).2.isLt
  have hle := hl (markerLabels l j).1
  simp only [markedMerge, Function.comp_apply, Sum.map_inr, binaryTailEquiv_inr]
  omega

private theorem markedMerge_injective {r : ℕ} (l : Fin (r + 2) → ℕ)
    (hl : ∀ i : Fin r, l i.succ.succ ≤ 1) :
    Function.Injective (fun j : Fin (markedCount l) => markedMerge l (.inr j)) := by
  intro j k h
  have he := Sum.inr_injective ((binaryTailEquiv r).injective h)
  have hinj : Function.Injective (fun p : (Σ i : Fin r, Fin (l i.succ.succ)) => p.1) := by
    rintro ⟨i,s⟩ ⟨i',t⟩ hi
    change i = i' at hi
    subst i'
    have hs := s.isLt
    have ht := t.isLt
    exact congrArg (Sigma.mk i) (Fin.ext (by have hh := hl i; omega))
  exact (markerLabels l).injective (hinj he)

private theorem exists_marker_in_row {q a b : ℕ} (u : Fin a × Fin b → FormLetter q)
    (i : Fin a) (j : Fin q) (h : 0 < rowPattern u i (.inr j)) :
    ∃ k : Fin b, u (i,k) = .inr j := by
  have hcard : 0 < Fintype.card {k : Fin b // u (i,k) = .inr j} := by
    simpa only [rowPattern, wordExponent_apply_eq_content,colouringContent,Nat.card_eq_fintype_card] using h
  obtain ⟨⟨k,hk⟩⟩ := Fintype.card_pos_iff.1 hcard
  exact ⟨k,hk⟩

/-- For a single-column tail, any form coefficient in a highest-vector equation
uses at most one marker. -/
theorem schur_order_of_separatedMarkers {r a b : ℕ} (l : Fin (r + 2) → ℕ)
    (hl : Antitone l) (hs : ∑ i, l i = a * b) (htail : ∀ i : Fin r, l i.succ.succ ≤ 1)
    (hchow : SeparatedMarkerDetection (markedCount l) a b) :
    schurMultiplicity a b l ≤ schurMultiplicity b a l := by
  apply schur_order_of_refinedChow l hl hs (markedRefines l)
  intro v hhigh hfix hz
  let u := refineWords (markedRefines l) v
  apply hchow _ (rowEquation_homogeneous _ u) (rowEquation_vars_degree _ u)
    (rowEquation_marker_homogeneous _ u) _ hz
  intro d hd j k hjk
  by_contra! hboth
  obtain ⟨w,i,hw,rfl⟩ := rowEquation_vars_word _ u hd
  obtain ⟨s,hs⟩ := exists_marker_in_row w.val i j (Nat.pos_of_ne_zero hboth.1)
  obtain ⟨t,ht⟩ := exists_marker_in_row w.val i k (Nat.pos_of_ne_zero hboth.2)
  let w' := mergeWord (markedRefines l) w
  have hsj : w'.val (i,s) = markedMerge l (.inr j) := congrArg (markedMerge l) hs
  have htk : w'.val (i,t) = markedMerge l (.inr k) := congrArg (markedMerge l) ht
  exact hw (highest_row_coeff_zero (fun e => hjk (markedMerge_injective l htail e))
    (markedMerge_singleton l htail j) (markedMerge_singleton l htail k)
    v hhigh hfix w' i s t hsj htk)

end
end OAI.Problem346.FiniteCharacter.Highest
