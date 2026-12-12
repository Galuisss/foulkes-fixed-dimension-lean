import Foulkes.Highest.Space
import Foulkes.Highest.Words

namespace OAI.Problem346.FiniteCharacter.Highest

open scoped BigOperators Classical
open Representation

noncomputable section

variable {a b r : ℕ} {C : Type}

/-- The sum of the column block action on words in the original grid. -/
def columnAverage (a b : ℕ) (l : C → ℕ) :
    (ContentColourings (Fin a × Fin b) C l →₀ ℂ) →ₗ[ℂ]
      (ContentColourings (Fin a × Fin b) C l →₀ ℂ) :=
  ∑ g : gridBlockGroup b a, youngPermutationRep _ _ l (transposedBlockHom a b g)

theorem columnAverage_apply (l : C → ℕ) (v : ContentColourings (Fin a × Fin b) C l →₀ ℂ) :
    columnAverage a b l v =
      ∑ g : gridBlockGroup b a, youngPermutationRep _ _ l (transposedBlockHom a b g) v := by
  simp only [columnAverage, LinearMap.sum_apply]

theorem columnAverage_fixed (l : C → ℕ) (v : ContentColourings (Fin a × Fin b) C l →₀ ℂ)
    (g : gridBlockGroup b a) :
    youngPermutationRep _ _ l (transposedBlockHom a b g) (columnAverage a b l v) =
      columnAverage a b l v := by
  rw [columnAverage_apply, map_sum]
  simp only [← Module.End.mul_apply, ← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft g) (fun k : gridBlockGroup b a =>
    youngPermutationRep _ _ l (transposedBlockHom a b k) v)

/-- Column block invariants in the same highest space used for row blocks. -/
abbrev transposedVectors (a b : ℕ) (l : Fin r → ℕ) :=
  Representation.invariants (k := ℂ) (G := ↥(gridBlockGroup b a))
    (V := ↥(space (Fin a × Fin b) l).toSubmodule) ((S (Fin a × Fin b) l).comp (transposedBlockHom a b))

theorem transposed_schur_finrank (a b : ℕ) (l : Fin r → ℕ) (hl : Antitone l)
    (hs : ∑ i, l i = a * b) : schurMultiplicity b a l = Module.finrank ℂ (transposedVectors a b l) := by
  let I := Fin a × Fin b
  have hsize : ∑ i, l i = Fintype.card I := by simpa [I] using hs
  obtain ⟨T,hT⟩ := jacobiTrudiYoungCharacter_is_irreducible I r l hl hsize
  obtain ⟨f,hf⟩ := embeds_in_space l hl hsize T hT
  obtain ⟨g,hg⟩ := embeds_from_space l T hT
  have he := same_character (W := ↥(space I l).toSubmodule) T.rep (S I l) f hf g hg
  have h := congrArg Complex.re (alternantCoefficient_eq_transposed_actual_characterPairing a b r l)
  rw [hT, he, characterPairing_re_eq_finrank,
    (inducedHomInvariantsEquiv (T:=↥(space I l).toSubmodule) (transposedBlockHom a b) (S I l)).finrank_eq,
    Complex.intCast_re] at h
  unfold schurMultiplicity transposedVectors
  exact_mod_cast h

private theorem columnAverage_mem (l : Fin r → ℕ) (v : Words (Fin a × Fin b) l)
    (hv : v ∈ (space (Fin a × Fin b) l).toSubmodule) :
    columnAverage a b l v ∈ (space (Fin a × Fin b) l).toSubmodule := by
  rw [columnAverage_apply]
  exact Submodule.sum_mem _ fun g _ => (space _ l).apply_mem_toSubmodule (transposedBlockHom a b g) hv

/-- Column averaging maps row-block highest vectors to column-block highest vectors. -/
def columnAverageHighest (l : Fin r → ℕ) : vectors a b l →ₗ[ℂ] transposedVectors a b l where
  toFun v := ⟨⟨columnAverage a b l v.val.val, columnAverage_mem l _ v.val.property⟩,
    fun g => Subtype.ext (columnAverage_fixed l v.val.val g)⟩
  map_add' _ _ := Subtype.ext (Subtype.ext (map_add (columnAverage a b l) _ _))
  map_smul' _ _ := Subtype.ext (Subtype.ext (map_smul (columnAverage a b l) _ _))

/-- A trivial kernel on row-block highest vectors gives the desired actual
Schur comparison. -/
theorem schur_order_of_columnAverage_kernel (l : Fin r → ℕ) (hl : Antitone l)
    (hs : ∑ i, l i = a * b)
    (hker : ∀ v : Words (Fin a × Fin b) l,
      v ∈ (space (Fin a × Fin b) l).toSubmodule →
      (∀ g : gridBlockGroup a b, Y (Fin a × Fin b) l g.val v = v) → columnAverage a b l v = 0 → v = 0) :
    schurMultiplicity a b l ≤ schurMultiplicity b a l := by
  rw [schur_finrank a b l hl hs, transposed_schur_finrank a b l hl hs]
  apply Int.ofNat_le.2
  apply LinearMap.finrank_le_finrank_of_injective (f := columnAverageHighest (a := a) (b := b) l)
  intro u v he
  have hmem := (space (Fin a × Fin b) l).toSubmodule.sub_mem u.val.property v.val.property
  have hfix (g : gridBlockGroup a b) : Y (Fin a × Fin b) l g.val (u.val.val - v.val.val) =
      u.val.val - v.val.val := by
    have hu : Y (Fin a × Fin b) l g.val u.val.val = u.val.val := congrArg Subtype.val (u.property g)
    have hv : Y (Fin a × Fin b) l g.val v.val.val = v.val.val := congrArg Subtype.val (v.property g)
    rw [map_sub, hu, hv]
  have hz : columnAverage a b l (u.val.val - v.val.val) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun z : transposedVectors a b l => z.val.val) he
  exact Subtype.ext (Subtype.ext (sub_eq_zero.mp (hker _ hmem hfix hz)))

end
end OAI.Problem346.FiniteCharacter.Highest
