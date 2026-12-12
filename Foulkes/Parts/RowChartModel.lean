import Foulkes.Parts.RowChartAction
import Foulkes.Parts.RowChartSurjective
import Foulkes.Highest.MarkedColumn
import Foulkes.Highest.BlockProduct

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Representation Foulkes.Finite OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {n d t : ℕ}

private theorem rowChart_blockAverage_of_symmetric {l : Fin (t + 1) → ℕ}
    (v : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l →₀ ℂ)
    (h : ∀ σ : Equiv.Perm (Fin n), rename (rowPermutation σ) (rowChart n d l v) = rowChart n d l v) :
    rowChart n d l (blockAverage n d l v) =
      (Fintype.card (gridBlockGroup n d) : ℂ) • rowChart n d l v := by
  have he (g : gridBlockGroup n d) : rowChart n d l (Y (Fin n × Fin d) l g.val v) = rowChart n d l v := by
    obtain ⟨σ,τ,hg⟩ := grid_block_decompose g
    rw [hg, map_mul, Module.End.mul_apply, rowChart_gridInnerPerm, rowChart_gridOuterPerm, h σ]
  rw [blockAverage_apply, map_sum]
  simp only [he, sum_const, card_univ, Nat.cast_smul_eq_nsmul]

/-- A symmetric, row-bounded chart invariant under upper unitriangular
substitutions lifts to a block-invariant highest vector. -/
theorem exists_highest_blockWord_of_rowChart (l : Fin (t + 1) → ℕ) (hsize : ∑ j, l j = n * d)
    (p : RowPolynomial ℂ n t)
    (hrow : ∀ e ∈ p.support, ∀ i, e.weight (rowWeight i) ≤ d)
    (hcol : p.IsWeightedHomogeneous (columnWeight n t) (stripExponent (fun j : Fin t => l j.succ)))
    (hrowSymm : ∀ σ : Equiv.Perm (Fin n), rename (rowPermutation σ) p = p)
    (hupper : ∀ (A : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ), A.IsUpperTriangular →
      (∀ i, A i i = 1) → rowChartAction n A p = p) :
    ∃ v : ContentColourings (Fin n × Fin d) (Fin (t + 1)) l →₀ ℂ,
      rowChart n d l v = p ∧
      (∀ g : gridBlockGroup n d, Y (Fin n × Fin d) l g.val v = v) ∧
      v ∈ (space (Fin n × Fin d) l).toSubmodule := by
  obtain ⟨u,hu,_⟩ := rowChart_surjective_inner l hsize p hrow hcol
  let N := Fintype.card (gridBlockGroup n d)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let v := (N : ℂ)⁻¹ • blockAverage n d l u
  have hv : rowChart n d l v = p := by
    change rowChart n d l ((N : ℂ)⁻¹ • blockAverage n d l u) = p
    rw [map_smul, rowChart_blockAverage_of_symmetric u (by simpa only [hu]), hu, smul_smul,
      inv_mul_cancel₀ hN, one_smul]
  have hvfix (g : gridBlockGroup n d) : Y (Fin n × Fin d) l g.val v = v := by
    change Y (Fin n × Fin d) l g.val ((N : ℂ)⁻¹ • blockAverage n d l u) = _
    rw [map_smul, blockAverage_fixed]
  exact ⟨v,hv,hvfix,rowChart_reflects_highest v hsize
    (fun τ => hvfix ⟨gridInnerPerm τ,gridInnerPerm_mem τ⟩) (by simpa only [hv])⟩

private theorem rowBound_add {p q : RowPolynomial ℂ n t}
    (hp : ∀ e ∈ p.support, ∀ i, e.weight (rowWeight i) ≤ d)
    (hq : ∀ e ∈ q.support, ∀ i, e.weight (rowWeight i) ≤ d) :
    ∀ e ∈ (p + q).support, ∀ i, e.weight (rowWeight i) ≤ d := by
  intro e he i
  by_contra! h
  have hp' : p.coeff e = 0 := by
    by_contra h'
    exact h.not_ge (hp e (mem_support_iff.2 h') i)
  have hq' : q.coeff e = 0 := by
    by_contra h'
    exact h.not_ge (hq e (mem_support_iff.2 h') i)
  exact (mem_support_iff.1 he) (by
    change p.coeff e + q.coeff e = 0
    rw [hp', hq', zero_add])

private theorem rowBound_smul {p : RowPolynomial ℂ n t} (c : ℂ)
    (hp : ∀ e ∈ p.support, ∀ i, e.weight (rowWeight i) ≤ d) :
    ∀ e ∈ (c • p).support, ∀ i, e.weight (rowWeight i) ≤ d := by
  intro e he i
  apply hp e _ i
  apply mem_support_iff.2
  intro hz
  exact (mem_support_iff.1 he) (by rw [coeff_smul, hz, smul_zero])

/-- The affine polynomial model of the block-invariant highest weight space. -/
def rowChartSpace (n d : ℕ) (tail : Fin t → ℕ) : Submodule ℂ (RowPolynomial ℂ n t) where
  carrier := {p | p.IsWeightedHomogeneous (columnWeight n t) (stripExponent tail) ∧
    (∀ e ∈ p.support, ∀ i, e.weight (rowWeight i) ≤ d) ∧
    (∀ σ : Equiv.Perm (Fin n), rename (rowPermutation σ) p = p) ∧
    (∀ A : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ,
       A.IsUpperTriangular → (∀ i, A i i = 1) → rowChartAction n A p = p)}
  zero_mem' := ⟨isWeightedHomogeneous_zero _ _ _, by simp, fun _ => map_zero _, fun _ _ _ => map_zero _⟩
  add_mem' := by
    rintro p q ⟨hg,hrow,hr,hA⟩ ⟨h'g,h'row,h'r,h'A⟩
    exact ⟨hg.add h'g,rowBound_add hrow h'row,fun σ => by rw [map_add, hr σ, h'r σ],
      fun A h₁ h₂ => by rw [map_add, hA A h₁ h₂, h'A A h₁ h₂]⟩
  smul_mem' := by
    rintro c p ⟨hg,hrow,hr,hA⟩
    have he : p.IsWeightedHomogeneous (columnWeight n t) (stripExponent tail) := hg
    exact ⟨by rw [smul_eq_C_mul]; exact he.C_mul c,rowBound_smul c hrow,fun σ => by rw [map_smul, hr σ],
      fun A h₁ h₂ => by rw [map_smul, hA A h₁ h₂]⟩

/-- The actual highest-weight and affine polynomial models are linearly equivalent. -/
def rowChartLinearEquiv (n d : ℕ) (l : Fin (t + 1) → ℕ) (hsize : ∑ j, l j = n * d) :
    ↥(vectors n d l) ≃ₗ[ℂ] ↥(rowChartSpace n d (fun j : Fin t => l j.succ)) := by
  let F := (rowChart n d l).comp ((space (Fin n × Fin d) l).toSubmodule.subtype.comp (vectors n d l).subtype)
  have hfix (v : ↥(vectors n d l)) (g : gridBlockGroup n d) :
      Y (Fin n × Fin d) l g.val v.val.val = v.val.val := congrArg Subtype.val (v.property g)
  have hF (v : ↥(vectors n d l)) : F v ∈ rowChartSpace n d (fun j : Fin t => l j.succ) := by
    exact ⟨rowChart_isColumnHomogeneous _, fun e he i => rowChart_support_rowWeight_le v.val.val i e he,
      rowChart_rowInvariant _ (hfix v), rowChartAction_fixes_highest _ hsize v.val.property⟩
  refine LinearEquiv.ofBijective (F.codRestrict _ hF) ⟨?_,?_⟩
  · intro u v h
    have he : rowChart n d l u.val.val = rowChart n d l v.val.val := congrArg Subtype.val h
    apply Subtype.ext
    apply Subtype.ext
    by_contra hneq
    let z := u.val.val - v.val.val
    have hf (τ : Fin n → Equiv.Perm (Fin d)) : Y (Fin n × Fin d) l (gridInnerPerm τ) z = z := by
      change Y (Fin n × Fin d) l (gridInnerPerm τ) (u.val.val - v.val.val) = u.val.val - v.val.val
      rw [map_sub, hfix u ⟨gridInnerPerm τ,gridInnerPerm_mem τ⟩,
        hfix v ⟨gridInnerPerm τ,gridInnerPerm_mem τ⟩]
    have hz := rowChart_ne_zero_of_innerInvariant z hf (sub_ne_zero.mpr hneq)
    exact hz (by change rowChart n d l (u.val.val - v.val.val) = 0; rw [map_sub, he, sub_self])
  · intro p
    obtain ⟨v,hv,hvfix,hvhighest⟩ := exists_highest_blockWord_of_rowChart l hsize p.val
      p.property.2.1 p.property.1 p.property.2.2.1 p.property.2.2.2
    let w : ↥(space (Fin n × Fin d) l).toSubmodule := ⟨v,hvhighest⟩
    have hw : w ∈ vectors n d l := fun g => Subtype.ext (hvfix g)
    exact ⟨⟨w,hw⟩,Subtype.ext hv⟩

theorem schurMultiplicity_eq_rowChart_finrank (n d : ℕ) (l : Fin (t + 1) → ℕ)
    (hsorted : Antitone l) (hsize : ∑ j, l j = n * d) :
    schurMultiplicity n d l =
      Module.finrank ℂ ↥(rowChartSpace n d (fun j : Fin t => l j.succ)) :=
  (schur_finrank n d l hsorted hsize).trans
    (congrArg (fun k : ℕ => (k : ℤ)) (rowChartLinearEquiv n d l hsize).finrank_eq)

end
end Foulkes.FixedScale.Parts
