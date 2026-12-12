import Foulkes.Parts.WordAdjoint
import Foulkes.Parts.HighestTriangular
import Foulkes.Parts.OrbitHighest

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset Representation OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {I : Type} [Fintype I] {t : ℕ}

def columnCharacter (l : Fin t → ℕ) (z : Fin t → ℂ) : ℂ := ∏ i, z i ^ l i

theorem colourChangeKernel_diagonal_eq (z : Fin t → ℂ) (u w : PositionColourings I (Fin t)) :
    colourChangeKernel (Matrix.diagonal z) u w =
      if u = w then columnCharacter (colouringContent u) z else 0 := by
  by_cases h : u = w
  · subst w
    simp only [colourChangeKernel, Matrix.diagonal_apply_eq, ite_true, columnCharacter]
    rw [← Fintype.prod_fiberwise u (fun p : I => z (u p))]
    apply prod_congr rfl
    intro i _
    have he (p : {p : I // u p = i}) : z (u p.val) = z i := congrArg z p.property
    simp only [he, prod_const, card_univ, colouringContent, Nat.card_eq_fintype_card]
  · rw [ite_eq_right h]
    obtain ⟨p,hp⟩ : ∃ p, u p ≠ w p := by
      by_contra! hn
      exact h (funext hn)
    exact prod_eq_zero (mem_univ p) (Matrix.diagonal_apply_ne _ hp)

theorem wordEuclideanAction_diagonal (z : Fin t → ℂ) (v : WordEuclidean I t)
    (u : PositionColourings I (Fin t)) :
    wordEuclideanAction (Matrix.diagonal z) v u = columnCharacter (colouringContent u) z * v u := by
  rw [wordEuclideanAction_apply, sum_eq_single u]
  · rw [colourChangeKernel_diagonal_eq, ite_eq_left rfl, mul_comm]
  · intro w _ hw
    rw [colourChangeKernel_diagonal_eq, ite_eq_right hw.symm, mul_zero]
  · simp

private theorem columnCharacter_test (l : Fin t → ℕ) (j : Fin t) :
    columnCharacter l (fun i => if i = j then 2 else 1) = 2 ^ l j := by
  rw [columnCharacter, prod_eq_single j]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- The indicated diagonal character singles out the prescribed content. -/
theorem word_zero_of_diagonal_eigen (v : WordEuclidean I t) (l : Fin t → ℕ)
    (h : ∀ z : Fin t → ℂ, wordEuclideanAction (Matrix.diagonal z) v = columnCharacter l z • v)
    (u : PositionColourings I (Fin t)) (hu : colouringContent u ≠ l) : v u = 0 := by
  obtain ⟨j,hj⟩ : ∃ j, colouringContent u j ≠ l j := by
    by_contra! hh
    exact hu (funext hh)
  let z (i : Fin t) : ℂ := if i = j then 2 else 1
  have he := congrArg (fun v : WordEuclidean I t => v u) (h z)
  rw [wordEuclideanAction_diagonal] at he
  change columnCharacter (colouringContent u) z * v u = columnCharacter l z * v u at he
  rw [columnCharacter_test, columnCharacter_test] at he
  by_contra hneq
  have hpow := mul_right_cancel₀ hneq he
  have hh : (2 : ℝ) ^ colouringContent u j = (2 : ℝ) ^ l j := by exact_mod_cast hpow
  exact hj ((pow_right_injective₀ (show (0 : ℝ) < 2 by norm_num) (show (2 : ℝ) ≠ 1 by norm_num)) hh)

/-- Read Euclidean word coefficients on a fixed content. -/
def wordContentVector (l : Fin t → ℕ) (v : WordEuclidean I t) : ContentColourings I (Fin t) l →₀ ℂ :=
  Finsupp.equivFunOnFinite.symm (fun w => v w.val)

/-- Embed a fixed-content coefficient vector in the Euclidean space of all words. -/
def wordContentInclude (l : Fin t → ℕ) : (ContentColourings I (Fin t) l →₀ ℂ) →ₗ[ℂ] WordEuclidean I t where
  toFun v := WithLp.toLp 2 (fun w => if hw : colouringContent w = l then v ⟨w,congrFun hw⟩ else 0)
  map_add' v f := by
    ext u
    by_cases h : colouringContent u = l
    · simp [h]
      rfl
    · simp [h]
  map_smul' c v := by
    ext u
    by_cases h : colouringContent u = l
    · simp [h]
      rfl
    · simp [h]

theorem wordContentInclude_wordContentVector (v : WordEuclidean I t) (l : Fin t → ℕ)
    (h : ∀ z : Fin t → ℂ, wordEuclideanAction (Matrix.diagonal z) v = columnCharacter l z • v) :
    wordContentInclude l (wordContentVector l v) = v := by
  ext u
  change (if hu : colouringContent u = l then (wordContentVector l v) ⟨u,congrFun hu⟩ else 0) = v u
  by_cases hu : colouringContent u = l
  · rw [dite_eq_left hu]
    rfl
  · rw [dite_eq_right hu, word_zero_of_diagonal_eigen v l h u hu]

private def wordContentEquiv (l : Fin t → ℕ) :
    {w : PositionColourings I (Fin t) // colouringContent w = l} ≃ ContentColourings I (Fin t) l where
  toFun w := ⟨w.val,congrFun w.property⟩
  invFun w := ⟨w.val,funext w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem wordContentVector_mem_highest (v : WordEuclidean I t) (l : Fin t → ℕ)
    (hD : ∀ z : Fin t → ℂ, wordEuclideanAction (Matrix.diagonal z) v = columnCharacter l z • v)
    (hU : ∀ A : Matrix (Fin t) (Fin t) ℂ, A.IsUpperTriangular → (∀ j, A j j = 1) →
      wordEuclideanAction A v = v) : wordContentVector l v ∈ (space I l).toSubmodule := by
  apply mem_highest_of_upperFixed
  intro A hA hd u
  have hh := congrArg (fun q : WordEuclidean I t => q u) (hU A hA hd)
  rw [wordEuclideanAction_apply] at hh
  let F (w : PositionColourings I (Fin t)) := v w * colourChangeKernel A u w
  change (∑ w, F w) = v u at hh
  rw [← Fintype.sum_subtype_add_sum_subtype (fun w => colouringContent w = l) F] at hh
  have hz : (∑ w : {q : PositionColourings I (Fin t) // colouringContent q ≠ l}, F w.val) = 0 := by
    apply sum_eq_zero
    intro w _
    change v w.val * colourChangeKernel A u w.val = 0
    rw [word_zero_of_diagonal_eigen v l hD _ w.property, zero_mul]
  rw [hz, add_zero] at hh
  have hsum := Fintype.sum_equiv (wordContentEquiv (I := I) l) (fun w => F w.val) (fun w => F w.val) (fun _ => rfl)
  have hh' : (∑ w : ContentColourings I (Fin t) l, F w.val) = v u := hsum.symm.trans hh
  change (∑ w : ContentColourings I (Fin t) l, F w.val) =
    (if hu : colouringContent u = l then v u else 0)
  rw [hh']
  by_cases hu : colouringContent u = l
  · rw [dite_eq_left hu]
  · rw [dite_eq_right hu, word_zero_of_diagonal_eigen v l hD u hu]

theorem wordContentVector_fixed (H : Subgroup (Equiv.Perm I)) (v : WordEuclidean I t) (l : Fin t → ℕ)
    (h : ∀ g : H, wordEuclideanPerm g.val v = v) (g : H) :
    Y I l g.val (wordContentVector l v) = wordContentVector l v := by
  ext u : 1
  obtain ⟨u,rfl⟩ := (MulAction.bijective g.val).surjective u
  change Finsupp.mapDomain (g.val • ·) (wordContentVector l v) (g.val • u) = _
  rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective g.val)]
  have he := congrArg (fun w : WordEuclidean I t => w (g.val • u.val)) (h g)
  rw [wordEuclideanPerm_apply, inv_smul_smul] at he
  exact he

end
end Foulkes.FixedScale.Parts
