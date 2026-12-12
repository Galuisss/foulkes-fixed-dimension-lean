import Foulkes.Highest.BlockCode
import Foulkes.Highest.Words

namespace OAI.Problem346.FiniteCharacter.Highest

open scoped BigOperators Classical
open Finset MvPolynomial

noncomputable section

variable {r n k d : ℕ} {l m p : Fin r → ℕ}

/-- Identify two disjoint rectangles of the same row width with stacked rows. -/
def gridSumEquiv (n k d : ℕ) : (Fin n × Fin d) ⊕ (Fin k × Fin d) ≃ Fin (n + k) × Fin d :=
  (Equiv.sumProdDistrib (Fin n) (Fin k) (Fin d)).symm.trans
    (Equiv.prodCongr finSumFinEquiv (Equiv.refl (Fin d)))

@[simp] theorem gridSumEquiv_inl (i : Fin n) (j : Fin d) :
    gridSumEquiv n k d (.inl (i, j)) = (i.castAdd k, j) := rfl

@[simp] theorem gridSumEquiv_inr (i : Fin k) (j : Fin d) :
    gridSumEquiv n k d (.inr (i, j)) = (i.natAdd n, j) := rfl

private theorem blockRowContent_joinWord_left (h : l + m = p)
    (u : Word (Fin n × Fin d) l) (v : Word (Fin k × Fin d) m) (i : Fin n) :
    blockRowContent (joinWord (gridSumEquiv n k d) h u v) (i.castAdd k) = blockRowContent u i := by
  unfold blockRowContent
  congr 1
  funext j
  simpa only [gridSumEquiv_inl] using joinWord_left (gridSumEquiv n k d) h u v (i, j)

private theorem blockRowContent_joinWord_right (h : l + m = p)
    (u : Word (Fin n × Fin d) l) (v : Word (Fin k × Fin d) m) (i : Fin k) :
    blockRowContent (joinWord (gridSumEquiv n k d) h u v) (i.natAdd n) = blockRowContent v i := by
  unfold blockRowContent
  congr 1
  funext j
  simpa only [gridSumEquiv_inr] using joinWord_right (gridSumEquiv n k d) h u v (i, j)

theorem blockMonomial_joinWord (h : l + m = p) (u : Word (Fin n × Fin d) l)
    (v : Word (Fin k × Fin d) m) :
    blockMonomial (joinWord (gridSumEquiv n k d) h u v) = blockMonomial u * blockMonomial v := by
  simp only [blockMonomial, Fin.prod_univ_add, blockRowContent_joinWord_left,
    blockRowContent_joinWord_right]

/-- The row-content encoding carries bilinear word concatenation to polynomial multiplication. -/
theorem blockCode_join (h : l + m = p) (u : Words (Fin n × Fin d) l)
    (v : Words (Fin k × Fin d) m) :
    blockCode (n + k) d p (join (gridSumEquiv n k d) h u v) =
      blockCode n d l u * blockCode k d m v := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu', add_mul]
  | single x a =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v v' hv hv' => simp only [map_add, hv, hv', mul_add]
    | single y b =>
      simp only [join_single, blockCode_single, blockMonomial_joinWord, smul_mul_smul_comm]

/-- Sum the action over all permutations of rows and all within-row permutations. -/
def blockAverage (n d : ℕ) (l : Fin r → ℕ) :
    Words (Fin n × Fin d) l →ₗ[ℂ] Words (Fin n × Fin d) l :=
  ∑ g : gridBlockGroup n d, (Y (Fin n × Fin d) l) g.val

theorem blockAverage_apply (v : Words (Fin n × Fin d) l) :
    blockAverage n d l v = ∑ g : gridBlockGroup n d, (Y (Fin n × Fin d) l) g.val v := by
  simp only [blockAverage, LinearMap.sum_apply]

theorem blockAverage_fixed (v : Words (Fin n × Fin d) l) (g : gridBlockGroup n d) :
    (Y (Fin n × Fin d) l) g.val (blockAverage n d l v) = blockAverage n d l v := by
  rw [blockAverage_apply, map_sum]
  simp only [← Module.End.mul_apply, ← map_mul, ← Subgroup.coe_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun h : gridBlockGroup n d => (Y (Fin n × Fin d) l) h.val v)

theorem blockCode_blockAverage (v : Words (Fin n × Fin d) l) :
    blockCode n d l (blockAverage n d l v) =
      (Fintype.card (gridBlockGroup n d) : ℂ) • blockCode n d l v := by
  rw [blockAverage_apply, map_sum]
  simp only [blockCode_invariant, sum_const, card_univ, Nat.cast_smul_eq_nsmul]

theorem blockAverage_ne_zero (v : Words (Fin n × Fin d) l) (hv : blockCode n d l v ≠ 0) :
    blockAverage n d l v ≠ 0 := by
  intro hz
  have he := blockCode_blockAverage v
  rw [hz, map_zero] at he
  exact (smul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hv) he.symm

end
end OAI.Problem346.FiniteCharacter.Highest
