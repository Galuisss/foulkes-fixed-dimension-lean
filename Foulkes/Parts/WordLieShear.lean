import Foulkes.Parts.WordLie
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Basis

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical Polynomial
open Finset Polynomial OAI.Problem346.FiniteCharacter

noncomputable section

variable {I : Type} [Fintype I] {t : ℕ}

private def shearEntry (i j a b : Fin t) : ℂ[X] :=
  C (if a = b then 1 else 0) + X * C (if a = i ∧ b = j then 1 else 0)

def wordShear (i j : Fin t) (c : ℂ) : Matrix (Fin t) (Fin t) ℂ :=
  Matrix.of (fun a b => (shearEntry i j a b).eval c)

theorem wordShear_eq_one_add_single (i j : Fin t) (c : ℂ) :
    wordShear i j c = 1 + Matrix.single i j c := by
  ext a b
  simp only [wordShear, Matrix.of_apply, shearEntry, eval_add, eval_C, eval_mul, eval_X,
    Matrix.add_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  by_cases ha : a = i
  · by_cases hb : b = j
    · simp [ha,hb]
    · simp [ha,hb,Ne.symm hb]
  · simp [ha,Ne.symm ha]

def shearCurve (i j : Fin t) (v : WordEuclidean I t) (u : PositionColourings I (Fin t)) :
    ℂ[X] :=
  ∑ w : PositionColourings I (Fin t), C (v w) * ∏ p, shearEntry i j (u p) (w p)

theorem shearCurve_eval (i j : Fin t) (v : WordEuclidean I t)
    (u : PositionColourings I (Fin t)) (c : ℂ) :
    (shearCurve i j v u).eval c = wordEuclideanAction (wordShear i j c) v u := by
  rw [wordEuclideanAction_apply, shearCurve]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, colourChangeKernel, wordShear, Matrix.of_apply]

private theorem shearCurve_eval_zero (i j : Fin t) (v : WordEuclidean I t)
    (u : PositionColourings I (Fin t)) : (shearCurve i j v u).eval 0 = v u := by
  unfold shearCurve
  simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, shearEntry, eval_add, eval_X, zero_mul, add_zero]
  rw [sum_eq_single u]
  · simp
  · intro w _ h
    obtain ⟨p,hp⟩ := Function.ne_iff.1 (Ne.symm h)
    rw [prod_eq_zero (mem_univ p) (ite_eq_right hp), mul_zero]
  · simp

private theorem shearEntry_derivative (i j a b : Fin t) :
    derivative (shearEntry i j a b) = C (if a = i ∧ b = j then 1 else 0) := by
  simp only [shearEntry, derivative_add, derivative_C, derivative_mul, derivative_X, one_mul, mul_zero, add_zero,
    zero_add]

private theorem shear_curve_slot_derivative {i j : Fin t} (hij : i ≠ j) (p : I)
    (v : WordEuclidean I t) (u : PositionColourings I (Fin t)) :
    (∑ w : PositionColourings I (Fin t), C (v w) *
      ((∏ s ∈ univ.erase p, shearEntry i j (u s) (w s)) * derivative (shearEntry i j (u p) (w p)))) =
      shearCurve i j (wordLieSlot p i j v) u := by
  unfold shearCurve
  rw [← Equiv.sum_comp (wordLieSwap p i j) (fun w => C (wordLieSlot p i j v w) *
    ∏ s, shearEntry i j (u s) (w s))]
  apply sum_congr rfl
  intro w _
  change _ = C (wordLieSlot p i j v (wordLieSwap p i j w)) *
    ∏ s, shearEntry i j (u s) ((wordLieSwap p i j w) s)
  rw [shearEntry_derivative, wordLieSwap_apply, wordLieSlot_apply, Function.update_self]
  by_cases hw : w p = j
  · have hup : Function.update w p j = w := by rw [← hw, Function.update_eq_self]
    rw [hw, Equiv.swap_apply_right, ite_eq_left rfl, Function.update_idem, hup,
      ← prod_erase_mul _ _ (mem_univ p), Function.update_self]
    have he : (∏ s ∈ univ.erase p, shearEntry i j (u s) (Function.update w p i s)) =
        ∏ s ∈ univ.erase p, shearEntry i j (u s) (w s) := by
      apply prod_congr rfl
      intro s hs
      rw [Function.update_of_ne (mem_erase.1 hs).1]
    rw [he]
    simp [shearEntry, hij]
  · have hσ : (Equiv.swap i j) (w p) ≠ i := fun h =>
      hw ((Equiv.swap i j).injective (h.trans (Equiv.swap_apply_right i j).symm))
    rw [ite_eq_right hσ]
    simp [hw]

theorem shearCurve_derivative {i j : Fin t} (hij : i ≠ j)
    (v : WordEuclidean I t) (u : PositionColourings I (Fin t)) :
    derivative (shearCurve i j v u) = shearCurve i j (wordLie i j v) u := by
  have hLeft : derivative (shearCurve i j v u) = ∑ p, shearCurve i j (wordLieSlot p i j v) u := by
    rw [shearCurve, derivative_sum]
    simp only [derivative_C_mul, derivative_prod_finset, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun p _ => shear_curve_slot_derivative hij p v u)
  rw [hLeft, wordLie, LinearMap.sum_apply]
  unfold shearCurve
  simp only [WithLp.ofLp_sum, Finset.sum_apply, map_sum, sum_mul]
  exact sum_comm

theorem wordShear_fixes_of_wordLie_zero {i j : Fin t} (hij : i ≠ j) (v : WordEuclidean I t)
    (hv : wordLie i j v = 0) (c : ℂ) : wordEuclideanAction (wordShear i j c) v = v := by
  apply PiLp.ext
  intro u
  have hd : derivative (shearCurve i j v u) = 0 := by
    rw [shearCurve_derivative hij, hv]
    simp [shearCurve]
  have he := eq_C_of_derivative_eq_zero hd
  rw [← shearCurve_eval, he, eval_C]
  have h0 := shearCurve_eval_zero i j v u
  rwa [he,eval_C] at h0

theorem wordLie_zero_of_wordShear_fixes {i j : Fin t} (hij : i ≠ j) (v : WordEuclidean I t)
    (hv : ∀ c : ℂ, wordEuclideanAction (wordShear i j c) v = v) : wordLie i j v = 0 := by
  apply PiLp.ext
  intro u
  have he : shearCurve i j v u = C (v u) := by
    apply Polynomial.funext
    intro c
    rw [shearCurve_eval, hv, eval_C]
  have hd := congrArg (fun p : ℂ[X] => derivative p) he
  rw [shearCurve_derivative hij, derivative_C] at hd
  have h := congrArg (fun p : ℂ[X] => p.eval 0) hd
  rw [shearCurve_eval_zero, eval_zero] at h
  exact h

end
end Foulkes.FixedScale.Parts
