import Foulkes.Parts.TriangularAction
import Foulkes.Parts.LeadingLU

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {I : Type} [Fintype I] {t : ℕ}

theorem colourChangeKernel_mul (A B : Matrix (Fin t) (Fin t) ℂ)
    (u w : PositionColourings I (Fin t)) :
    colourChangeKernel (A * B) u w =
      ∑ z : PositionColourings I (Fin t), colourChangeKernel A u z * colourChangeKernel B z w := by
  simp only [colourChangeKernel, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  let E : (I → Fin t) ≃ PositionColourings I (Fin t) := Equiv.refl _
  refine Fintype.sum_equiv E
    (fun z => ∏ p, A (u p) (z p) * B (z p) (w p))
    (fun z => (∏ p, A (u p) (z p)) * ∏ p, B (z p) (w p)) (fun z => ?_)
  exact prod_mul_distrib

theorem colourChangeKernel_lower_eq_zero (L : Matrix (Fin t) (Fin t) ℂ)
    (hL : L.IsLowerTriangular) (u w : PositionColourings I (Fin t))
    (h : level (colouringContent u) < level (colouringContent w)) :
    colourChangeKernel L u w = 0 := by
  obtain ⟨p,hp⟩ : ∃ p, u p < w p := by
    by_contra! hn
    have hle : (∑ p, (w p).val) ≤ ∑ p, (u p).val := sum_le_sum (fun p _ => hn p)
    rw [← level_colouringContent, ← level_colouringContent] at hle
    exact h.not_ge hle
  exact prod_eq_zero (mem_univ p) (hL hp)

/-- Coefficientwise invariance of a weight vector under upper unitriangular matrices. -/
def UpperFixed {l : Fin t → ℕ} (v : ContentColourings I (Fin t) l →₀ ℂ) : Prop :=
  ∀ (A : Matrix (Fin t) (Fin t) ℂ), A.IsUpperTriangular → (∀ i, A i i = 1) →
    ∀ u : PositionColourings I (Fin t),
      (∑ w : ContentColourings I (Fin t) l, v w * colourChangeKernel A u w.val) =
        if hu : colouringContent u = l then v ⟨u,congrFun hu⟩ else 0

theorem upperFixed_of_mem_highest {l : Fin t → ℕ} {v : ContentColourings I (Fin t) l →₀ ℂ}
    (hv : v ∈ (space I l).toSubmodule) : UpperFixed v :=
  fun A hA hd => upperUnitriangular_fixes_highest A hA hd v hv

private theorem upperCoeff_eq {l : Fin t → ℕ} {v : ContentColourings I (Fin t) l →₀ ℂ}
    (hv : UpperFixed v) (U : Matrix (Fin t) (Fin t) ℂ)
    (hU : U.IsUpperTriangular) (hd : ∀ i, U i i ≠ 0) (u : PositionColourings I (Fin t)) :
    (∑ w : ContentColourings I (Fin t) l, v w * colourChangeKernel U u w.val) =
      (∏ p, U (u p) (u p)) * (if hu : colouringContent u = l then v ⟨u,congrFun hu⟩ else 0) := by
  let W : Matrix (Fin t) (Fin t) ℂ := Matrix.of (fun i j => U i j / U i i)
  have hW : W.IsUpperTriangular := by
    intro i j h
    simp only [W, Matrix.of_apply, hU h, zero_div]
  have hD (i : Fin t) : W i i = 1 := div_self (hd i)
  have he (w : ContentColourings I (Fin t) l) :
      colourChangeKernel U u w.val = (∏ p, U (u p) (u p)) * colourChangeKernel W u w.val := by
    unfold colourChangeKernel
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p _
    change U (u p) (w.val p) = U (u p) (u p) * (U (u p) (w.val p) / U (u p) (u p))
    rw [mul_comm, div_mul_cancel₀ _ (hd _)]
  simp_rw [he, mul_left_comm (v _), ← mul_sum]
  rw [hv W hW hD u]

private theorem lowerCoeff_eq_zero_of_leadingRegular {l : Fin t → ℕ}
    {v : ContentColourings I (Fin t) l →₀ ℂ} (hv : UpperFixed v)
    (A : Matrix (Fin t) (Fin t) ℂ) (hA : LeadingRegular A)
    (u : PositionColourings I (Fin t)) (hu : level (colouringContent u) < level l) :
    ∑ w : ContentColourings I (Fin t) l, v w * colourChangeKernel A u w.val = 0 := by
  obtain ⟨L,U,hL,hU,hLU⟩ := exists_lu_of_leadingRegular A hA
  have hdet : A.det ≠ 0 := by
    cases t with
    | zero =>
      simp
    | succ t =>
      have h := hA (t + 1) (by omega) le_rfl
      convert h using 2
      ext i j
      rfl
  have hUdet : U.det ≠ 0 := by
    intro h
    exact hdet (by rw [hLU, Matrix.det_mul, h, mul_zero])
  have hd (i : Fin t) : U i i ≠ 0 := (Matrix.IsUpperTriangular.det_ne_zero_iff hU).1 hUdet i
  rw [hLU]
  simp_rw [colourChangeKernel_mul, mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc, mul_comm (v _) (colourChangeKernel L _ _), mul_assoc, ← mul_sum,
    upperCoeff_eq hv U hU hd]
  apply sum_eq_zero
  intro z _
  by_cases hz : colouringContent z = l
  · rw [colourChangeKernel_lower_eq_zero L hL u z (by rwa [hz]), zero_mul]
  · rw [dite_eq_right hz, mul_zero, mul_zero]

/-- Every matrix coefficient going to a lower level vanishes on an upper-fixed weight vector. -/
theorem lowerCoeff_eq_zero_of_upperFixed {l : Fin t → ℕ}
    {v : ContentColourings I (Fin t) l →₀ ℂ} (hv : UpperFixed v)
    (A : Matrix (Fin t) (Fin t) ℂ)
    (u : PositionColourings I (Fin t)) (hu : level (colouringContent u) < level l) :
    ∑ w : ContentColourings I (Fin t) l, v w * colourChangeKernel A u w.val = 0 := by
  let Q : Polynomial ℂ := ∑ w : ContentColourings I (Fin t) l,
    Polynomial.C (v w) * ∏ p : I, ((if u p = w.val p then Polynomial.X else 0)
      + Polynomial.C (A (u p) (w.val p)))
  have hQ (z : ℂ) : Q.eval z = ∑ w : ContentColourings I (Fin t) l,
      v w * colourChangeKernel (Matrix.scalar _ z + A) u w.val := by
    simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_add, colourChangeKernel, Matrix.add_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply]
    apply sum_congr rfl
    intro w _
    congr 1
    apply prod_congr rfl
    intro p _
    split <;> simp
  have hzero : Q = 0 := by
    by_contra hq
    obtain ⟨z,hz,hr⟩ := exists_leadingRegular_scalar_add A Q.roots.toFinset
    have he : Q.eval z = 0 := (hQ z).trans (lowerCoeff_eq_zero_of_leadingRegular hv _ hr u hu)
    exact hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).2 he))
  have he := hQ 0
  rw [hzero, Polynomial.eval_zero, map_zero, zero_add] at he
  exact he.symm

end
end Foulkes.FixedScale.Parts
