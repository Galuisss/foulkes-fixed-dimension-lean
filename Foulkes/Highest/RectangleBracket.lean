import Foulkes.Highest.Join

namespace OAI.Problem346.FiniteCharacter.Highest

open scoped BigOperators Classical
open Finset Representation

noncomputable section

variable {h : ℕ}

/-- The determinant of the coordinate vectors indicated by a list of colours. -/
def columnValue (u : Fin h → Fin h) : ℂ :=
  if hu : Function.Bijective u then ((Equiv.Perm.sign (Equiv.ofBijective u hu) : ℤ) : ℂ) else 0

@[simp] theorem columnValue_perm (σ : Equiv.Perm (Fin h)) :
    columnValue σ = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  rw [columnValue, dite_eq_left σ.bijective]
  congr 3
  ext i
  rfl

theorem columnValue_eq_zero_iff (u : Fin h → Fin h) :
    columnValue u = 0 ↔ ¬ Function.Bijective u := by
  by_cases hu : Function.Bijective u
  · rw [columnValue, dite_eq_left hu]
    exact iff_of_false (Int.cast_ne_zero.mpr (Units.ne_zero _)) (not_not_intro hu)
  · rw [columnValue, dite_eq_right hu]
    exact iff_of_true rfl hu

theorem columnValue_mul_self (u : Fin h → Fin h) (hu : Function.Bijective u) :
    columnValue u * columnValue u = 1 := by
  let σ := Equiv.ofBijective u hu
  change columnValue σ * columnValue σ = 1
  rw [columnValue_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

theorem columnValue_comp_perm (u : Fin h → Fin h) (σ : Equiv.Perm (Fin h)) :
    columnValue (u ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * columnValue u := by
  by_cases hu : Function.Bijective u
  · let τ := Equiv.ofBijective u hu
    change columnValue (τ * σ : Equiv.Perm (Fin h)) = _
    rw [show u = ⇑τ from rfl, columnValue_perm, columnValue_perm]
    simp [mul_comm]
  · have hc : ¬ Function.Bijective (u ∘ σ) := by
      intro hg
      exact hu ⟨hg.1.of_comp_right σ.surjective, hg.2.of_comp⟩
    rw [(columnValue_eq_zero_iff _).2 hc, (columnValue_eq_zero_iff _).2 hu, mul_zero]

section Brackets

variable {I B : Type} [Fintype I] [Fintype B]

/-- The word vector with coefficient the product of the determinants on all brackets. -/
def bracketProduct (e : B × Fin h ≃ I) (l : Fin h → ℕ) : Words I l :=
  (Finsupp.linearEquivFunOnFinite ℂ ℂ (Word I l)).symm fun w =>
    ∏ b : B, columnValue (fun i => w.val (e (b, i)))

@[simp] theorem bracketProduct_apply (e : B × Fin h ≃ I) (l : Fin h → ℕ) (w : Word I l) :
    bracketProduct e l w = ∏ b : B, columnValue (fun i => w.val (e (b, i))) := rfl

/-- Apply a position permutation to one bracket. -/
private def bracketPerm (e : B × Fin h ≃ I) (b : B) (σ : Equiv.Perm (Fin h)) : Equiv.Perm I :=
  e.permCongr (Equiv.prodCongrRight fun j : B => if j = b then σ else 1)

omit [Fintype I] [Fintype B] in
private theorem bracketPerm_symm_apply (e : B × Fin h ≃ I) (b j : B) (σ : Equiv.Perm (Fin h))
    (i : Fin h) : (bracketPerm e b σ).symm (e (j, i)) =
      e (j, (if j = b then σ.symm else 1) i) := by
  change e ((Equiv.prodCongrRight (fun k : B => if k = b then σ else 1)).symm
    (e.symm (e (j, i)))) = _
  rw [Equiv.symm_apply_apply]
  change e (j, (if j = b then σ else 1).symm i) = _
  split_ifs <;> rfl

private theorem bracketProduct_smul (e : B × Fin h ≃ I) (l : Fin h → ℕ)
    (b : B) (σ : Equiv.Perm (Fin h)) (w : Word I l) :
    bracketProduct e l (bracketPerm e b σ • w) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * bracketProduct e l w := by
  simp only [bracketProduct_apply]
  have hterm (j : B) :
      columnValue (fun i => (bracketPerm e b σ • w).val (e (j, i))) =
        (if j = b then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 1) *
          columnValue (fun i => w.val (e (j, i))) := by
    change columnValue (fun i => w.val ((bracketPerm e b σ).symm (e (j, i)))) = _
    simp_rw [bracketPerm_symm_apply]
    by_cases hj : j = b
    · rw [ite_eq_left hj, ite_eq_left hj]
      change columnValue ((fun i => w.val (e (j, i))) ∘ ⇑σ.symm) = _
      rw [columnValue_comp_perm, Equiv.Perm.sign_symm]
    · simp [hj]
  simp_rw [hterm]
  rw [prod_mul_distrib, Fintype.prod_eq_single b (fun j hj => by simp [hj])]
  simp

private theorem bracketProduct_swap_eigen (e : B × Fin h ≃ I) (l : Fin h → ℕ)
    (b : B) {i j : Fin h} (hij : i ≠ j) :
    Y I l (bracketPerm e b (Equiv.swap i j)) (bracketProduct e l) = -bracketProduct e l := by
  let g := bracketPerm e b (Equiv.swap i j)
  ext w : 1
  obtain ⟨u, rfl⟩ := (MulAction.bijective g).surjective w
  rw [Y_apply]
  have hh := bracketProduct_smul e l b (Equiv.swap i j) u
  rw [Equiv.Perm.sign_swap hij] at hh
  simp [g, hh]

omit [Fintype I] [Fintype B] in
private theorem bracketPerm_swap_fixes (e : B × Fin h ≃ I) (m : Fin h → ℕ)
    (b : B) {i j : Fin h} (w : Word I m) (hij : w.val (e (b, i)) = w.val (e (b, j))) :
    bracketPerm e b (Equiv.swap i j) • w = w := by
  apply Subtype.ext
  funext x
  obtain ⟨⟨b', k⟩, rfl⟩ := e.surjective x
  change w.val ((bracketPerm e b (Equiv.swap i j)).symm (e (b', k))) = _
  rw [bracketPerm_symm_apply]
  by_cases hb : b' = b
  · subst b'
    simpa only [ite_true, Equiv.symm_swap] using
      Equiv.apply_swap_eq_self (v := fun a => w.val (e (b, a))) hij k
  · simp [hb]

/-- Products of determinants on disjoint brackets give highest vectors of
rectangular content. A word of lower content has a repeated colour in some bracket. -/
theorem bracketProduct_mem (e : B × Fin h ≃ I) (l : Fin h → ℕ)
    (hl : ∀ i, l i = Fintype.card B) : bracketProduct e l ∈ (space I l).toSubmodule := by
  intro m _ hlt f
  ext w : 1
  change f (bracketProduct e l) w = 0
  by_contra hn
  have hinj (b : B) : Function.Injective (fun i => w.val (e (b, i))) := by
    intro i j hij
    by_contra! hne
    let g := bracketPerm e b (Equiv.swap i j)
    have hfix : g • w = w := bracketPerm_swap_fixes e m b w hij
    have he := (Y_apply g (f (bracketProduct e l)) w).symm
    rw [hfix, ← IntertwiningMap.isIntertwining, show Y I l g (bracketProduct e l) =
      -bracketProduct e l from bracketProduct_swap_eigen e l b hne, map_neg, Finsupp.neg_apply] at he
    exact hn (by linear_combination (1 / 2 : ℂ) * he)
  have heq (i : Fin h) : m i = l i := by
    rw [hl i, ← w.property i, content_count,
      ← Equiv.sum_comp e (fun x => if w.val x = i then (1 : ℕ) else 0), Fintype.sum_prod_type]
    have hsum (b : B) : (∑ j, if w.val (e (b, j)) = i then (1 : ℕ) else 0) = 1 := by
      let σ : Equiv.Perm (Fin h) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (hinj b))
      change (∑ j, if σ j = i then (1 : ℕ) else 0) = 1
      rw [Equiv.sum_comp σ (fun j => if j = i then (1 : ℕ) else 0)]
      simp
    simp_rw [hsum]
    simp
  exact (lt_irrefl _ ((congrArg level (funext heq)) ▸ hlt)).elim

end Brackets

end
end OAI.Problem346.FiniteCharacter.Highest
