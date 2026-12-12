import Foulkes.Finite.YoungDegree
import Foulkes.Finite.SourceSupportBlock

namespace OAI.Problem346.FiniteCharacter
noncomputable section
open scoped BigOperators Classical
open Representation

/-- Every dominant alternating coefficient is an actual finite-group multiplicity. -/
theorem alternantCoefficient_nonneg_dominant (a b n : ℕ) (lam : Fin n → ℕ)
    (hlam : Antitone lam) (hdegree : (∑ i, lam i) = a * b) :
    0 ≤ Foulkes.Finite.alternantCoefficient n b a
      (fun i => lam i + Foulkes.Finite.weightStaircase n i) := by
  obtain ⟨T, hT⟩ := jacobiTrudiYoungCharacter_is_irreducible (Fin a × Fin b) n lam hlam
    (by simpa only [Fintype.card_prod, Fintype.card_fin] using hdegree)
  have h := congrArg Complex.re (alternantCoefficient_eq_actual_characterPairing a b n lam)
  rw [hT, characterPairing_re_eq_finrank] at h
  simp only [Complex.intCast_re] at h
  have hnonneg : (0 : ℝ) ≤
      (Foulkes.Finite.alternantCoefficient n b a
        (fun i => lam i + Foulkes.Finite.weightStaircase n i) : ℝ) := by
    rw [h]
    positivity
  exact_mod_cast hnonneg

universe u

/-- Dominant coefficient comparison alone yields the original equivariant
embedding in every finite-dimensional complex vector space. -/
theorem glEmbedding_of_dominant_order (a b : ℕ)
    (hle : ∀ lam : DominantContent a (a * b),
      Foulkes.Finite.alternantCoefficient a b a
        (fun i => lam.val i + Foulkes.Finite.weightStaircase a i) ≤
      Foulkes.Finite.alternantCoefficient a a b
        (fun i => lam.val i + Foulkes.Finite.weightStaircase a i))
    (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ L : SymPow a (SymPow b V) →ₗ[ℂ] SymPow b (SymPow a V),
      IsGLEquivariantEmbedding a b V L :=
  glEmbedding_of_dominant_alternant_order a b
    (fun lam => alternantCoefficient_nonneg_dominant a b a lam.val lam.property.1 lam.property.2) hle V


end
end OAI.Problem346.FiniteCharacter
