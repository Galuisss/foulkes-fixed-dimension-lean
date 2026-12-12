import Foulkes.Parts.WordAdjoint

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical InnerProductSpace
open Finset OAI.Problem346.FiniteCharacter

noncomputable section

variable {I : Type} [Fintype I] {t : ℕ}

/-- One matrix unit acting on one position of a word. -/
def wordLieSlot (p : I) (i j : Fin t) : Module.End ℂ (WordEuclidean I t) where
  toFun v := WithLp.toLp 2 (fun w => if w p = i then v (Function.update w p j) else 0)
  map_add' v w := by
    apply PiLp.ext
    intro u
    by_cases hu : u p = i <;> simp [hu]
  map_smul' a v := by
    apply PiLp.ext
    intro u
    by_cases hu : u p = i <;> simp [hu]

theorem wordLieSlot_apply (p : I) (i j : Fin t) (v : WordEuclidean I t)
    (u : PositionColourings I (Fin t)) :
    wordLieSlot p i j v u = if u p = i then v (Function.update u p j) else 0 := rfl

theorem wordLieSlot_mul_same (p : I) (i j k l : Fin t) :
    wordLieSlot p i j * wordLieSlot p k l = if j = k then wordLieSlot p i l else 0 := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro u
  by_cases h : j = k <;> by_cases hu : u p = i <;>
    simp [Module.End.mul_apply, wordLieSlot_apply, h, hu, Function.update_idem]

theorem wordLieSlot_commute_ne {p q : I} (hpq : p ≠ q) (i j k l : Fin t) :
    Commute (wordLieSlot p i j) (wordLieSlot q k l) := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro u
  have h : Function.update (Function.update u p j) q l =
      Function.update (Function.update u q l) p j := by
    funext s
    by_cases hs : s = p
    · subst s
      rw [Function.update_of_ne hpq, Function.update_self, Function.update_self]
    · by_cases hq : s = q
      · subst s
        rw [Function.update_of_ne hpq.symm, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hq, Function.update_of_ne hs,
          Function.update_of_ne hs, Function.update_of_ne hq]
  by_cases hi : u p = i <;> by_cases hk : u q = k <;>
    simp [Module.End.mul_apply, wordLieSlot_apply, hi, hk, Function.update_of_ne hpq,
      Function.update_of_ne hpq.symm, h]

def wordLieSwap (p : I) (i j : Fin t) : Equiv.Perm (PositionColourings I (Fin t)) :=
  Equiv.piCongrRight (fun q => if q = p then Equiv.swap i j else Equiv.refl _)

omit [Fintype I] in
theorem wordLieSwap_apply (p : I) (i j : Fin t) (u : PositionColourings I (Fin t)) :
    wordLieSwap p i j u = Function.update u p ((Equiv.swap i j) (u p)) := by
  funext q
  change (if q = p then Equiv.swap i j else Equiv.refl _) (u q) = _
  by_cases h : q = p
  · subst q
    simp
  · simp [h]

theorem wordLieSlot_adjoint (p : I) (i j : Fin t) :
    (wordLieSlot p i j).adjoint = wordLieSlot p j i := by
  symm
  apply (LinearMap.eq_adjoint_iff _ _).2
  intro v w
  rw [PiLp.inner_apply, PiLp.inner_apply]
  let f (u : PositionColourings I (Fin t)) := ⟪wordLieSlot p j i v u, w u⟫_ℂ
  change ∑ u, f u = _
  rw [← Equiv.sum_comp (wordLieSwap p i j) f]
  apply sum_congr rfl
  intro u _
  change ⟪wordLieSlot p j i v (wordLieSwap p i j u), w (wordLieSwap p i j u)⟫_ℂ =
    ⟪v u, wordLieSlot p i j w u⟫_ℂ
  rw [wordLieSwap_apply, wordLieSlot_apply, wordLieSlot_apply, Function.update_self]
  by_cases h : u p = i
  · rw [h, Equiv.swap_apply_left, ite_eq_left rfl, ite_eq_left rfl, Function.update_idem, ← h]
    rw [Function.update_eq_self]
  · have h' : (Equiv.swap i j) (u p) ≠ j := fun he =>
      h ((Equiv.swap i j).injective (he.trans (Equiv.swap_apply_left i j).symm))
    rw [ite_eq_right h', ite_eq_right h, inner_zero_left, inner_zero_right]

/-- The matrix-unit action obtained by summing over word positions. -/
def wordLie (i j : Fin t) : Module.End ℂ (WordEuclidean I t) :=
  ∑ p, wordLieSlot p i j

theorem wordLie_adjoint (i j : Fin t) :
    (wordLie (I := I) i j).adjoint = wordLie j i := by
  simp only [wordLie, map_sum, wordLieSlot_adjoint]

theorem wordLie_diagonal_apply (i : Fin t) (v : WordEuclidean I t)
    (u : PositionColourings I (Fin t)) :
    wordLie i i v u = (colouringContent u i : ℂ) * v u := by
  rw [wordLie, LinearMap.sum_apply, WithLp.ofLp_sum]
  simp only [Finset.sum_apply, wordLieSlot_apply]
  have h (p : I) : (if u p = i then v (Function.update u p i) else 0) =
      if u p = i then v u else 0 := by
    split_ifs with hp
    · rw [← hp, Function.update_eq_self]
    · rfl
  simp_rw [h]
  rw [← sum_filter, sum_const, nsmul_eq_mul, colouringContent, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

theorem wordLie_commutator (i j k l : Fin t) :
    wordLie (I := I) i j * wordLie k l - wordLie k l * wordLie i j =
      (if j = k then wordLie i l else 0) - (if l = i then wordLie k j else 0) := by
  unfold wordLie
  have hExpand (f g : I → Module.End ℂ (WordEuclidean I t)) :
      (∑ p, f p) * (∑ q, g q) = ∑ p, ∑ q, f p * g q := by
    rw [sum_mul]
    simp only [mul_sum]
  rw [hExpand, hExpand, sum_comm (f := fun q p => wordLieSlot q k l * wordLieSlot p i j),
    ← sum_sub_distrib]
  have hSlot (p : I) :
      (∑ q, (wordLieSlot p i j * wordLieSlot q k l - wordLieSlot q k l * wordLieSlot p i j)) =
      (if j = k then wordLieSlot p i l else 0) - (if l = i then wordLieSlot p k j else 0) := by
    rw [sum_eq_single p]
    · rw [wordLieSlot_mul_same, wordLieSlot_mul_same]
    · intro q _ hq
      rw [(wordLieSlot_commute_ne hq.symm i j k l).eq, sub_self]
    · simp
  simp_rw [← sum_sub_distrib, hSlot]
  by_cases h₁ : j = k <;> by_cases h₂ : l = i <;> simp [h₁, h₂, sum_sub_distrib]

theorem wordLieSlot_perm (g : Equiv.Perm I) (p : I) (i j : Fin t) (v : WordEuclidean I t) :
    wordLieSlot (g p) i j (wordEuclideanPerm g v) = wordEuclideanPerm g (wordLieSlot p i j v) := by
  apply PiLp.ext
  intro u
  simp only [wordLieSlot_apply, wordEuclideanPerm_apply]
  have hAt : (g⁻¹ • u) p = u (g p) := rfl
  rw [hAt]
  by_cases hi : u (g p) = i
  · rw [ite_eq_left hi, ite_eq_left hi]
    apply congrArg (fun w : PositionColourings I (Fin t) => v w)
    funext s
    change Function.update u (g p) j (g s) = Function.update (g⁻¹ • u) p j s
    by_cases hs : s = p
    · subst s
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun h => hs (g.injective h)), Function.update_of_ne hs]
      rfl
  · rw [ite_eq_right hi, ite_eq_right hi]

theorem wordLie_perm (g : Equiv.Perm I) (i j : Fin t) (v : WordEuclidean I t) :
    wordLie i j (wordEuclideanPerm g v) = wordEuclideanPerm g (wordLie i j v) := by
  simp only [wordLie, LinearMap.sum_apply, map_sum]
  rw [← Equiv.sum_comp g (fun p => wordLieSlot p i j (wordEuclideanPerm g v))]
  simp only [wordLieSlot_perm]

end
end Foulkes.FixedScale.Parts
