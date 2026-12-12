import Foulkes.Highest.MarkedEquation

namespace OAI.Problem346.FiniteCharacter.Highest

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.MarkedBinary

noncomputable section

variable {a b q : ℕ}

private theorem grid_perm_rows (g : gridBlockGroup a b) :
    ∃ σ : Equiv.Perm (Fin a), ∀ p, (g.val p).1 = σ p.1 := by
  refine Subgroup.closure_induction (p := fun g _ => ∃ σ : Equiv.Perm (Fin a),
    ∀ p, (g p).1 = σ p.1) ?_ ?_ ?_ ?_ g.property
  · rintro _ (⟨τ, rfl⟩ | ⟨σ, rfl⟩)
    · exact ⟨1, fun _ => rfl⟩
    · exact ⟨σ, fun _ => rfl⟩
  · exact ⟨1, fun _ => rfl⟩
  · rintro g k _ _ ⟨σ,hσ⟩ ⟨τ,hτ⟩
    exact ⟨σ * τ, fun p => (hσ (k p)).trans (congrArg σ (hτ p))⟩
  · rintro g _ ⟨σ,hσ⟩
    refine ⟨σ.symm, fun p => ?_⟩
    apply σ.injective
    change σ (g.symm p).1 = σ (σ.symm p.1)
    simpa only [Equiv.apply_symm_apply] using (hσ (g.symm p)).symm

/-- Every block permutation is a permutation of rows followed by within-row permutations. -/
theorem grid_block_decompose (g : gridBlockGroup a b) :
    ∃ (σ : Equiv.Perm (Fin a)) (τ : Fin a → Equiv.Perm (Fin b)),
      g.val = gridInnerPerm τ * gridOuterPerm σ := by
  obtain ⟨σ,hσ⟩ := grid_perm_rows g
  let ρ := g.val * (gridOuterPerm (b := b) σ)⁻¹
  have hρ (p : Fin a × Fin b) : (ρ p).1 = p.1 := by
    change (g.val ((gridOuterPerm σ).symm p)).1 = p.1
    rw [hσ, gridOuterPerm_symm_apply, Equiv.apply_symm_apply]
  have hi (p : Fin a × Fin b) : (ρ.symm p).1 = p.1 := by
    simpa only [Equiv.apply_symm_apply] using (hρ (ρ.symm p)).symm
  let τ (i : Fin a) : Equiv.Perm (Fin b) := {
    toFun := fun j => (ρ (i,j)).2
    invFun := fun j => (ρ.symm (i,j)).2
    left_inv := fun j => by
      have he : (i, (ρ (i,j)).2) = ρ (i,j) := Prod.ext (hρ (i,j)).symm rfl
      change (ρ.symm (i, (ρ (i,j)).2)).2 = j
      rw [he, Equiv.symm_apply_apply]
    right_inv := fun j => by
      have he : (i, (ρ.symm (i,j)).2) = ρ.symm (i,j) := Prod.ext (hi (i,j)).symm rfl
      change (ρ (i, (ρ.symm (i,j)).2)).2 = j
      rw [he, Equiv.apply_symm_apply] }
  have he : ρ = gridInnerPerm τ := by
    ext p : 1
    exact Prod.ext (hρ p) rfl
  exact ⟨σ,τ,by rw [← he]; simp [ρ]⟩

private def columnInner (τ : Fin b → Equiv.Perm (Fin a)) : gridBlockGroup b a :=
  ⟨gridInnerPerm τ, gridInnerPerm_mem τ⟩

private def columnOuter (σ : Equiv.Perm (Fin b)) : gridBlockGroup b a :=
  ⟨gridOuterPerm σ, gridOuterPerm_mem σ⟩

private theorem columnMonomial_inner {l : FormLetter q → ℕ} (w : MarkedWord a b q l)
    (τ : Fin b → Equiv.Perm (Fin a)) :
    columnMonomial ((transposedBlockHom a b (columnInner τ) • w).val) = columnMonomial w.val := by
  unfold columnMonomial
  conv_lhs => rw [prod_comm]
  conv_rhs => rw [prod_comm]
  apply prod_congr rfl
  intro j _
  exact Equiv.prod_comp (τ j).symm (fun i => X (factorOccurrence j (w.val (i,j))))

private theorem columnEvaluation_inner {l : FormLetter q → ℕ} (v : MarkedWords a b q l)
    (τ : Fin b → Equiv.Perm (Fin a)) :
    columnEvaluation l (youngPermutationRep _ _ l (transposedBlockHom a b (columnInner τ)) v) =
      columnEvaluation l v := by
  let g := transposedBlockHom a b (columnInner τ)
  unfold columnEvaluation
  apply Fintype.sum_equiv (MulAction.toPerm g).symm
  intro w
  let u := (MulAction.toPerm g).symm w
  have hu : g • u = w := (MulAction.toPerm g).apply_symm_apply _
  change C (youngPermutationRep _ _ l g v w) * columnMonomial w.val = C (v u) * columnMonomial u.val
  rw [← hu]
  have he : youngPermutationRep _ _ l g v (g • u) = v u :=
    Finsupp.mapDomain_apply_of_injective (MulAction.injective g) v u
  rw [he, columnMonomial_inner]

/-- On a row-invariant vector, every column-block permutation has the same column evaluation. -/
private theorem columnEvaluation_block {l : FormLetter q → ℕ} (v : MarkedWords a b q l)
    (hv : ∀ g : gridBlockGroup a b, youngPermutationRep _ _ l g.val v = v)
    (g : gridBlockGroup b a) :
    columnEvaluation l (youngPermutationRep _ _ l (transposedBlockHom a b g) v) = columnEvaluation l v := by
  obtain ⟨σ,τ,hg⟩ := grid_block_decompose g
  have h : g = columnInner τ * columnOuter σ := Subtype.ext hg
  rw [h, map_mul, map_mul, Module.End.mul_apply, columnEvaluation_inner]
  exact congrArg (columnEvaluation l) (hv ⟨gridInnerPerm (fun _ => σ),gridInnerPerm_mem _⟩)

/-- If column averaging kills a row-invariant vector, the corresponding
equation vanishes on the actual universal product of linear factors. -/
theorem rowEquation_restrict_zero_of_columnAverage_zero {l : FormLetter q → ℕ}
    (v : MarkedWords a b q l)
    (hv : ∀ g : gridBlockGroup a b, youngPermutationRep _ _ l g.val v = v)
    (hz : columnAverage a b l v = 0) :
    aeval (formalCoefficients b q) (rowEquation l v) = 0 := by
  rw [rowEquation_restrict v hv]
  have he : columnEvaluation l (columnAverage a b l v) =
      ∑ g : gridBlockGroup b a, columnEvaluation l (youngPermutationRep _ _ l (transposedBlockHom a b g) v) := by
    rw [columnAverage_apply]
    unfold columnEvaluation
    simp only [Finsupp.finsetSum_apply, map_sum, sum_mul]
    rw [sum_comm]
  simp only [columnEvaluation_block v hv, sum_const, card_univ] at he
  rw [hz, show columnEvaluation l 0 = 0 by simp [columnEvaluation], ← Nat.cast_smul_eq_nsmul ℂ] at he
  by_contra h
  exact (smul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h) he.symm

end
end OAI.Problem346.FiniteCharacter.Highest
