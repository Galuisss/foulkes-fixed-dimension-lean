import Foulkes.Parts.WordLieShear
import Mathlib.Data.Finset.Sort

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset OAI.Problem346.FiniteCharacter

noncomputable section

variable {I : Type} [Fintype I] {t : ℕ}

theorem wordEuclideanAction_mul (A B : Matrix (Fin t) (Fin t) ℂ) (v : WordEuclidean I t) :
    wordEuclideanAction (A * B) v = wordEuclideanAction A (wordEuclideanAction B v) := by
  apply PiLp.ext
  intro u
  simp only [wordEuclideanAction_apply]
  have hKernel (w : PositionColourings I (Fin t)) :
      colourChangeKernel (A * B) u w = ∑ x : PositionColourings I (Fin t),
        colourChangeKernel A u x * colourChangeKernel B x w := by
    simp only [colourChangeKernel, Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib]
    rfl
  simp_rw [hKernel, mul_sum, sum_mul]
  rw [sum_comm (f := fun w x => v w * (colourChangeKernel A u x * colourChangeKernel B x w))]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro w _
  ring

theorem wordEuclideanAction_one (v : WordEuclidean I t) :
    wordEuclideanAction (1 : Matrix (Fin t) (Fin t) ℂ) v = v := by
  apply PiLp.ext
  intro u
  rw [wordEuclideanAction_apply, sum_eq_single u]
  · simp [colourChangeKernel]
  · intro w _ hw
    obtain ⟨p,hp⟩ := Function.ne_iff.1 (Ne.symm hw)
    have hz : (1 : Matrix (Fin t) (Fin t) ℂ) (u p) (w p) = 0 := Matrix.one_apply_ne hp
    rw [colourChangeKernel, prod_eq_zero (mem_univ p) hz, mul_zero]
  · simp

private theorem wordEuclideanAction_sum_fixed {J : Type*} (l : List J)
    (B : J → Matrix (Fin t) (Fin t) ℂ) (v : WordEuclidean I t)
    (hProd : l.Pairwise (fun p q => B p * B q = 0))
    (hFix : ∀ j ∈ l, wordEuclideanAction (1 + B j) v = v) :
    wordEuclideanAction (1 + (l.map B).sum) v = v := by
  induction l with
  | nil => simp [wordEuclideanAction_one]
  | cons a l ih =>
    rw [List.pairwise_cons] at hProd
    have hz : B a * (l.map B).sum = 0 := by
      rw [← List.sum_map_mul_left]
      exact List.sum_eq_zero fun b hb => by
        obtain ⟨j,hj,rfl⟩ := List.mem_map.1 hb
        exact hProd.1 j hj
    have he : 1 + (B a + (l.map B).sum) = (1 + B a) * (1 + (l.map B).sum) := by
      simp only [add_mul, mul_add, one_mul, mul_one, hz, add_zero]
      abel
    simp only [List.map_cons, List.sum_cons]
    rw [he, wordEuclideanAction_mul, ih hProd.2 (fun j hj => hFix j (List.mem_cons_of_mem _ hj)),
      hFix a List.mem_cons_self]

private def upperColumn (A : Matrix (Fin t) (Fin t) ℂ) (j : Fin t) : Matrix (Fin t) (Fin t) ℂ :=
  ∑ i ∈ univ.filter (· < j), Matrix.single i j (A i j)

private theorem upperColumn_apply (A : Matrix (Fin t) (Fin t) ℂ) (j p q : Fin t) :
    upperColumn A j p q = if p < j ∧ q = j then A p q else 0 := by
  simp only [upperColumn, Matrix.sum_apply]
  by_cases hp : p < j
  · rw [sum_eq_single_of_mem p (mem_filter.2 ⟨mem_univ _,hp⟩)]
    · by_cases h : q = j
      · subst q; simp [hp, Matrix.single]
      · simp [hp,h,Ne.symm h,Matrix.single]
    · intro i _ hi
      simp [Matrix.single, hi]
  · rw [ite_eq_right (fun he => hp he.1)]
    apply sum_eq_zero
    intro i hi
    have hne : i ≠ p := fun h => hp (h ▸ (mem_filter.1 hi).2)
    simp [Matrix.single,hne]

private theorem upperColumn_mul_zero (A : Matrix (Fin t) (Fin t) ℂ) {j k : Fin t}
    (h : k ≤ j) : upperColumn A j * upperColumn A k = 0 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply sum_eq_zero
  intro i _
  by_cases hi : i = j
  · subst i
    rw [upperColumn_apply A k j q, ite_eq_right (fun he => h.not_gt he.1), mul_zero]
  · rw [upperColumn_apply A j p i, ite_eq_right (fun he => hi he.2), zero_mul]

private theorem one_add_upperColumn_sum (A : Matrix (Fin t) (Fin t) ℂ) (hA : A.IsUpperTriangular)
    (hd : ∀ j, A j j = 1) : 1 + ∑ j, upperColumn A j = A := by
  ext p q
  rw [Matrix.add_apply, Matrix.sum_apply, sum_eq_single q]
  · rw [upperColumn_apply]
    rcases lt_trichotomy p q with h | rfl | h
    · simp [h, h.ne]
    · simp [hd]
    · simp [not_lt_of_ge h.le, h.ne.symm, hA h]
  · intro j _ hj
    rw [upperColumn_apply, ite_eq_right (fun he => hj he.2.symm)]
  · simp

/-- A word killed by the upper matrix units is fixed by all upper unitriangular changes of color. -/
theorem wordEuclideanAction_upper_of_wordLie_zero (v : WordEuclidean I t)
    (hv : ∀ i j, i < j → wordLie i j v = 0) (A : Matrix (Fin t) (Fin t) ℂ)
    (hA : A.IsUpperTriangular) (hd : ∀ j, A j j = 1) : wordEuclideanAction A v = v := by
  have hCol (j : Fin t) : wordEuclideanAction (1 + upperColumn A j) v = v := by
    let s := univ.filter (fun i : Fin t => i < j)
    let l := s.sort
    let B (i : Fin t) := Matrix.single i j (A i j)
    have he : (l.map B).sum = upperColumn A j := by
      change (Multiset.map B (↑(s.sort) : Multiset (Fin t))).sum = _
      rw [sort_eq]
      rfl
    rw [← he]
    apply wordEuclideanAction_sum_fixed
    · apply List.pairwise_iff_get.2
      intro p q _
      have hq := List.get_mem l q
      have hq' : l.get q < j := (mem_filter.1 ((mem_sort _).1 hq)).2
      exact Matrix.single_mul_single_of_ne _ _ _ _ hq'.ne.symm _
    · intro i hi
      have hi' : i < j := (mem_filter.1 ((mem_sort _).1 hi)).2
      change wordEuclideanAction (1 + Matrix.single i j (A i j)) v = _
      rw [← wordShear_eq_one_add_single]
      exact wordShear_fixes_of_wordLie_zero hi'.ne v (hv i j hi') _
  let columns := (univ : Finset (Fin t)).sort (· ≥ ·)
  have he : (columns.map (upperColumn A)).sum = ∑ j, upperColumn A j := by
    change (Multiset.map (upperColumn A) (↑((univ : Finset (Fin t)).sort (· ≥ ·)) :
      Multiset (Fin t))).sum = _
    rw [sort_eq]
    rfl
  rw [← one_add_upperColumn_sum A hA hd, ← he]
  apply wordEuclideanAction_sum_fixed
  · exact (pairwise_sort _ _).imp (fun h => upperColumn_mul_zero A h)
  · exact fun j _ => hCol j

end
end Foulkes.FixedScale.Parts
