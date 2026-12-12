import Foulkes.Parts.TriangularAction
import Foulkes.Parts.Multisymmetric
import Foulkes.Parts.RowLeading
import Foulkes.Parts.CenteredLift

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial OAI.Problem346.FiniteCharacter Foulkes.Finite
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {n d t : ℕ}

def chartLetter (i : Fin n) (j : Fin (t + 1)) : RowPolynomial ℂ n t :=
  Fin.cases 1 (fun k => X (i,k)) j

/-- Dehomogenize the first colour in each row of a rectangular word. -/
def wordRowChart (w : PositionColourings (Fin n × Fin d) (Fin (t + 1))) : RowPolynomial ℂ n t :=
  ∏ p : Fin n × Fin d, chartLetter p.1 (w p)

/-- Linear extension of the dehomogenized word encoding. -/
def rowChart (n d : ℕ) (l : Fin (t + 1) → ℕ) :
    (ContentColourings (Fin n × Fin d) (Fin (t + 1)) l →₀ ℂ) →ₗ[ℂ] RowPolynomial ℂ n t :=
  Finsupp.linearCombination ℂ (fun w => wordRowChart w.val)

theorem rowChart_apply (l : Fin (t + 1) → ℕ)
    (v : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l →₀ ℂ) :
    rowChart n d l v = ∑ w : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l,
      C (v w) * wordRowChart w.val := by
  let F (w : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l) (c : ℂ) :=
    c • wordRowChart w.val
  unfold rowChart
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype v F (fun _ => zero_smul _ _)]
  simp only [F, smul_eq_C_mul]

def translateMatrix (c : Fin t → ℂ) : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ :=
  Matrix.of (fun i j => Fin.cases (Fin.cases 1 c j) (fun k => if j = k.succ then 1 else 0) i)

theorem translateMatrix_upper (c : Fin t → ℂ) : (translateMatrix c).IsUpperTriangular := by
  intro i j h
  cases i using Fin.cases with
  | zero => exact (not_lt_of_ge (Fin.zero_le j) h).elim
  | succ i =>
    simp only [translateMatrix, Matrix.of_apply, Fin.cases_succ]
    exact ite_eq_right h.ne

theorem translateMatrix_diagonal (c : Fin t → ℂ) (i : Fin (t + 1)) :
    translateMatrix c i i = 1 := by
  cases i using Fin.cases <;> simp [translateMatrix]

theorem translateRows_chartLetter (c : Fin t → ℂ) (i : Fin n) (j : Fin (t + 1)) :
    translateRows (fun h => C (c h)) (chartLetter i j) =
      ∑ h : Fin (t + 1), C (translateMatrix c h j) * chartLetter i h := by
  rw [Fin.sum_univ_succ]
  cases j using Fin.cases with
  | zero =>
    simp [chartLetter, translateMatrix, eq_comm]
  | succ j =>
    simp only [chartLetter, translateMatrix, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero]
    rw [translateRows, aeval_X, sum_eq_single j]
    · simp [add_comm]
    · intro b _ h
      simp [Ne.symm h]
    · simp

private theorem translateRows_wordRowChart (c : Fin t → ℂ)
    (w : PositionColourings (Fin n × Fin d) (Fin (t + 1))) :
    translateRows (fun h => C (c h)) (wordRowChart w) =
      ∑ u : PositionColourings (Fin n × Fin d) (Fin (t + 1)),
        C (colourChangeKernel (translateMatrix c) u w) * wordRowChart u := by
  unfold wordRowChart
  rw [map_prod]
  simp_rw [translateRows_chartLetter]
  rw [Fintype.prod_sum]
  let E : ((Fin n × Fin d) → Fin (t + 1)) ≃ PositionColourings (Fin n × Fin d) (Fin (t + 1)) :=
    Equiv.refl _
  refine Fintype.sum_equiv E
    (fun u => ∏ i, C (translateMatrix c (u i) (w i)) * chartLetter i.1 (u i))
    (fun u => C (colourChangeKernel (translateMatrix c) u w) * ∏ p, chartLetter p.1 (u p))
    (fun u => ?_)
  change (∏ i, C (translateMatrix c (u i) (w i)) * chartLetter i.1 (u i)) =
    C (colourChangeKernel (translateMatrix c) u w) * ∏ p, chartLetter p.1 (u p)
  rw [prod_mul_distrib, colourChangeKernel, map_prod]

private def contentAsEqualityEquiv (l : Fin (t + 1) → ℕ) :
    {u : PositionColourings (Fin n × Fin d) (Fin (t + 1)) // colouringContent u = l} ≃
      ContentColourings (Fin n × Fin d) (Fin (t + 1)) l where
  toFun u := ⟨u.val,congrFun u.property⟩
  invFun u := ⟨u.val,funext u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Highest words give translation-invariant polynomials after dehomogenization. -/
theorem rowChart_translationInvariant
    {l : Fin (t + 1) → ℕ} (v : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l →₀ ℂ)
    (hv : v ∈ (space (Fin n × Fin d) l).toSubmodule) (c : Fin t → ℂ) :
    translateRows (fun i => C (c i)) (rowChart n d l v) = rowChart n d l v := by
  rw [rowChart_apply, map_sum]
  have hC (z : ℂ) : (translateRows (fun i : Fin t => (C (c i) : RowPolynomial ℂ n t))) (C z) = C z := by
    rw [translateRows, aeval_C, algebraMap_eq]
  simp only [map_mul, hC, translateRows_wordRowChart]
  simp_rw [mul_sum]
  rw [sum_comm]
  let F (u : PositionColourings (Fin n × Fin d) (Fin (t + 1))) :=
    C (∑ w : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l,
      v w * colourChangeKernel (translateMatrix c) u w.val) * wordRowChart u
  have hF : (∑ u : PositionColourings (Fin n × Fin d) (Fin (t + 1)),
      ∑ w : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l,
        C (v w) * (C (colourChangeKernel (translateMatrix c) u w.val) * wordRowChart u)) = ∑ u, F u := by
    apply sum_congr rfl
    intro u _
    simp only [F, map_sum, map_mul, sum_mul, mul_assoc]
  rw [hF, ← Fintype.sum_subtype_add_sum_subtype (fun u => colouringContent u = l) F]
  have hz : ∑ u : {u : PositionColourings (Fin n × Fin d) (Fin (t + 1)) // colouringContent u ≠ l},
      F u.val = 0 := by
    apply sum_eq_zero
    intro u _
    unfold F
    rw [upperUnitriangular_fixes_highest _ (translateMatrix_upper c) (translateMatrix_diagonal c) v hv,
      dite_eq_right u.property, map_zero, zero_mul]
  rw [hz, add_zero]
  refine Fintype.sum_equiv (contentAsEqualityEquiv (n := n) (d := d) l) _ _ (fun u => ?_)
  unfold F
  rw [upperUnitriangular_fixes_highest _ (translateMatrix_upper c) (translateMatrix_diagonal c) v hv,
    dite_eq_left u.property]
  rfl

private theorem rename_wordRowChart (σ : Equiv.Perm (Fin n))
    (w : PositionColourings (Fin n × Fin d) (Fin (t + 1))) :
    rename (rowPermutation σ) (wordRowChart w) = wordRowChart (gridOuterPerm (b := d) σ • w) := by
  unfold wordRowChart
  rw [map_prod]
  calc
    _ = ∏ p : Fin n × Fin d, chartLetter (σ p.1) (w p) := by
      apply prod_congr rfl
      intro p _
      cases w p using Fin.cases <;> simp [chartLetter, rowPermutation]
    _ = _ := by
      let g := gridOuterPerm (b := d) σ
      have h (p : Fin n × Fin d) : (g • w) (g p) = w p :=
        congrArg w (g.symm_apply_apply p)
      have he := Equiv.prod_comp g (fun p => chartLetter p.1 ((g • w) p))
      simp only [h] at he
      exact he

/-- Outer position permutations act by renaming rows in the chart. -/
theorem rowChart_gridOuterPerm {l : Fin (t + 1) → ℕ}
    (v : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l →₀ ℂ)
    (σ : Equiv.Perm (Fin n)) :
    rowChart n d l (Y (Fin n × Fin d) l (gridOuterPerm σ) v) = rename (rowPermutation σ) (rowChart n d l v) := by
  have h : (rename (rowPermutation σ)).toLinearMap.comp (rowChart n d l) =
      (rowChart n d l).comp (Y (Fin n × Fin d) l (gridOuterPerm σ)) := by
    apply Finsupp.lhom_ext'
    intro w
    apply LinearMap.ext
    intro c
    change rename (rowPermutation σ) (rowChart n d l (Finsupp.single w c)) =
      rowChart n d l (Y (Fin n × Fin d) l (gridOuterPerm σ) (Finsupp.single w c))
    rw [permutationRep_single]
    simp only [rowChart, Finsupp.linearCombination_single, map_smul, rename_wordRowChart]
    rfl
  exact (LinearMap.congr_fun h v).symm

/-- Invariance under the block group descends to row symmetry in the chart. -/
theorem rowChart_rowInvariant {l : Fin (t + 1) → ℕ}
    (v : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l →₀ ℂ)
    (hv : ∀ g : gridBlockGroup n d, Y (Fin n × Fin d) l g.val v = v)
    (σ : Equiv.Perm (Fin n)) : rename (rowPermutation σ) (rowChart n d l v) = rowChart n d l v := by
  rw [← rowChart_gridOuterPerm, hv ⟨gridOuterPerm σ, gridOuterPerm_mem σ⟩]

def chartLetterExponent (i : Fin n) (j : Fin (t + 1)) : Fin n × Fin t →₀ ℕ :=
  Fin.cases 0 (fun h => Finsupp.single (i,h) 1) j

def chartExponent (w : PositionColourings (Fin n × Fin d) (Fin (t + 1))) : Fin n × Fin t →₀ ℕ :=
  ∑ p : Fin n × Fin d, chartLetterExponent p.1 (w p)

theorem wordRowChart_eq_monomial (w : PositionColourings (Fin n × Fin d) (Fin (t + 1))) :
    wordRowChart w = monomial (chartExponent w) 1 := by
  unfold wordRowChart chartExponent
  rw [monomial_sum_one]
  apply prod_congr rfl
  intro p _
  cases w p using Fin.cases <;> simp [chartLetter, chartLetterExponent, X]

theorem chartExponent_rowWeight_le (w : PositionColourings (Fin n × Fin d) (Fin (t + 1))) (j : Fin n) :
    (chartExponent w).weight (rowWeight j) ≤ d := by
  unfold chartExponent
  rw [map_sum]
  calc
    _ ≤ ∑ p : Fin n × Fin d, if p.1 = j then 1 else 0 := by
      apply sum_le_sum
      intro p _
      cases w p using Fin.cases <;>
        simp [chartLetterExponent, Finsupp.weight_single, rowWeight]
    _ = _ := by
      rw [Fintype.sum_prod_type' (f := fun i (_ : Fin d) => if i = j then (1 : ℕ) else 0)]
      simp

/-- Every monomial of a rectangular chart has degree at most the block width in each row. -/
theorem rowChart_support_rowWeight_le {l : Fin (t + 1) → ℕ}
    (v : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l →₀ ℂ) (j : Fin n)
    (e : Fin n × Fin t →₀ ℕ) (he : e ∈ (rowChart n d l v).support) :
    e.weight (rowWeight j) ≤ d := by
  by_contra! hh
  apply (mem_support_iff.1 he)
  rw [rowChart_apply, coeff_sum]
  apply sum_eq_zero
  intro w _
  rw [wordRowChart_eq_monomial, C_mul_monomial, mul_one, coeff_monomial]
  exact ite_eq_right (fun (heq : chartExponent w.val = e) =>
    hh.not_ge (heq ▸ chartExponent_rowWeight_le w.val j))

theorem chartExponent_columnWeight (w : PositionColourings (Fin n × Fin d) (Fin (t + 1))) :
    (chartExponent w).weight (columnWeight n t) = stripExponent (fun j : Fin t => colouringContent w j.succ) := by
  ext j
  unfold chartExponent
  rw [map_sum, Finsupp.finsetSum_apply, stripExponent_apply, colouringContent_count]
  apply sum_congr rfl
  intro p _
  cases h : w p using Fin.cases
  · simp [chartLetterExponent, (Fin.succ_ne_zero j).symm]
  · simp [chartLetterExponent, Finsupp.weight_single, columnWeight, Finsupp.single_apply, eq_comm]

theorem rowChart_isColumnHomogeneous {l : Fin (t + 1) → ℕ}
    (v : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l →₀ ℂ) :
    (rowChart n d l v).IsWeightedHomogeneous (columnWeight n t) (stripExponent (fun i : Fin t => l i.succ)) := by
  rw [rowChart_apply]
  apply IsWeightedHomogeneous.sum
  intro w _
  rw [wordRowChart_eq_monomial, C_mul_monomial, mul_one]
  apply isWeightedHomogeneous_monomial
  rw [chartExponent_columnWeight, funext w.property]

/-- The top coefficient of the highest-weight row chart remains translation-invariant
in the other rows. -/
theorem rowChart_top_translationInvariant {l : Fin (t + 1) → ℕ}
    (v : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l →₀ ℂ)
    (hv : v ∈ (space (Fin n × Fin d) l).toSubmodule) (j : Fin n) (c : Fin t → ℂ) :
    translateOtherRows j c (rowDegreePart j d (rowChart n d l v)) = rowDegreePart j d (rowChart n d l v) :=
  topRowPart_invariant_other_rows j d c (rowChart n d l v)
    (rowChart_support_rowWeight_le v j) (rowChart_translationInvariant v hv c)

end
end Foulkes.FixedScale.Parts
