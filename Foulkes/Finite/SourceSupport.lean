import Foulkes.Finite.CharacterYoung
import Foulkes.Finite.CharacterVirtual
import Mathlib.Data.Fin.Tuple.Sort

namespace OAI.Problem346.FiniteCharacter

open Representation
open scoped BigOperators Classical
noncomputable section

abbrev DominantContent (r N : ℕ) := {l : Fin r → ℕ // Antitone l ∧ ∑ i, l i = N}

instance (r N : ℕ) : Finite (DominantContent r N) := by
  let code (l : DominantContent r N) (i : Fin r) : Fin (N+1) :=
    ⟨l.val i, Nat.lt_succ_of_le (by
      exact (Finset.single_le_sum (f := l.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq l.property.2)⟩
  apply Finite.of_injective code
  intro l m h
  exact Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i))

instance (r N : ℕ) : Fintype (DominantContent r N) := Fintype.ofFinite _

def pairingFunctional {G : Type*} [Group G] [Fintype G] (χ : G → ℂ) : (G → ℂ) →ₗ[ℂ] ℂ where
  toFun := characterPairing χ
  map_add' x y := by simp [characterPairing, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c x := by
    simp only [characterPairing, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_assoc c]
    rw [← Finset.mul_sum, mul_left_comm]

private def recolour {I : Type} [Fintype I] {r : ℕ} (l : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    ContentColourings I (Fin r) l ≃ ContentColourings I (Fin r) (l ∘ σ) where
  toFun c := ⟨fun j => σ.symm (c.val j), fun i => by
    change _ = l (σ i)
    rw [← c.property (σ i)]
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl I) (fun j => by simp [Equiv.symm_apply_eq]))⟩
  invFun c := ⟨fun j => σ (c.val j), fun i => by
    have hh := c.property (σ.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hh
    rw [← hh]
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl I) (fun j => by simp [Equiv.eq_symm_apply]))⟩
  left_inv c := Subtype.ext (funext fun _ => σ.apply_symm_apply _)
  right_inv c := Subtype.ext (funext fun _ => σ.symm_apply_apply _)

theorem young_character_recolour {I : Type} [Fintype I] {r : ℕ} (l : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    (youngPermutationRep I (Fin r) (l ∘ σ)).character = (youngPermutationRep I (Fin r) l).character := by
  classical
  funext g
  rw [permutationRep_character, permutationRep_character]
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (recolour (I := I) l σ).symm
  intro c
  constructor
  · intro h
    exact congrArg (recolour l σ).symm h
  · intro h
    apply (recolour l σ).symm.injective
    exact h

private theorem jt_total {r : ℕ} (l : Fin r → ℕ) (σ : Equiv.Perm (Fin r))
    (h : ∀ i, 0 ≤ jacobiTrudiContent l σ i) :
    (∑ i, (jacobiTrudiContent l σ i).toNat) = ∑ i, l i := by
  apply Int.ofNat_inj.mp
  push_cast
  simp_rw [Int.toNat_of_nonneg (h _), jacobiTrudiContent, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [Equiv.sum_comp σ (fun i : Fin r => (i.val : ℤ))]
  abel

/-- The bounded-row Young modules and their Jacobi–Trudi characters span the same
space. Orthogonality and the number of dominant contents suffice for completeness. -/
theorem jt_span_eq_young {I : Type} [Fintype I] (r N : ℕ)
    (ortho : ∀ l m : DominantContent r N,
      characterPairing (jacobiTrudiYoungCharacter I l.val) (jacobiTrudiYoungCharacter I m.val) =
        if l=m then 1 else 0) :
    Submodule.span ℂ (Set.range (fun l : DominantContent r N => jacobiTrudiYoungCharacter I l.val)) =
    Submodule.span ℂ (Set.range (fun l : DominantContent r N => (youngPermutationRep I (Fin r) l.val).character)) := by
  classical
  let X (l : DominantContent r N) := jacobiTrudiYoungCharacter I l.val
  let Y (l : DominantContent r N) := (youngPermutationRep I (Fin r) l.val).character
  let W := Submodule.span ℂ (Set.range Y)
  have hsub : Submodule.span ℂ (Set.range X) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    change jacobiTrudiYoungCharacter I l.val ∈ W
    have he : jacobiTrudiYoungCharacter I l.val =
        ∑ σ : Equiv.Perm (Fin r), (if ∀ i, 0 ≤ jacobiTrudiContent l.val σ i
          then (σ.sign : ℤ) else 0 : ℂ) •
            (youngPermutationRep I (Fin r) (fun i => (jacobiTrudiContent l.val σ i).toNat)).character := by
      funext g
      unfold jacobiTrudiYoungCharacter
      rw [Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro σ _
      split_ifs <;> simp
    rw [he]
    apply W.sum_mem
    intro σ _
    split_ifs with h
    · apply W.smul_mem
      let c i := (jacobiTrudiContent l.val σ i).toNat
      let τ := Tuple.sort (α := ℕᵒᵈ) c
      let m : DominantContent r N := ⟨c ∘ τ, Tuple.monotone_sort (α := ℕᵒᵈ) c, by
        change ∑ i, c (τ i) = N
        rw [Equiv.sum_comp τ c]
        exact (jt_total l.val σ h).trans l.property.2⟩
      change (youngPermutationRep I (Fin r) c).character ∈ W
      rw [← young_character_recolour c τ]
      exact Submodule.subset_span (Set.mem_range_self (f := Y) m)
    · simp
  have hind : LinearIndependent ℂ X := by
    apply Fintype.linearIndependent_iff.mpr
    intro z hz i
    have hh := congrArg (pairingFunctional (X i)) hz
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hh
    change (∑ j, z j * characterPairing (X i) (X j)) = 0 at hh
    simpa only [X, ortho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hh
  apply Submodule.eq_of_le_of_finrank_le hsub
  rw [finrank_span_eq_card hind]
  exact finrank_range_le_card Y

end
end OAI.Problem346.FiniteCharacter
