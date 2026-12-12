import Foulkes.Finite.CharacterVirtual
import Foulkes.Finite.RepresentationTransfer
import Foulkes.Finite.Weights

namespace OAI.Problem346.FiniteCharacter

noncomputable section
open scoped BigOperators TensorProduct Classical
open Representation
open Module

def colouringIndexEquiv (I : Type) (n : ℕ) : (I → Fin n) ≃ PositionColourings I (Fin n) :=
  Equiv.refl _

def tensorColouringBasis (I : Type) [Fintype I] (n : ℕ) :
    Basis (PositionColourings I (Fin n)) ℂ (⨂[ℂ] _ : I, (Fin n → ℂ)) :=
  (Basis.piTensorProduct (fun _ : I => Pi.basisFun ℂ (Fin n))).reindex (colouringIndexEquiv I n)

@[simp] theorem tensorColouringBasis_apply (I : Type) [Fintype I] (n : ℕ)
    (c : PositionColourings I (Fin n)) :
    tensorColouringBasis I n c = PiTensorProduct.tprod ℂ (fun p => Pi.basisFun ℂ (Fin n) (c p)) := by
  simp only [tensorColouringBasis, Basis.reindex_apply, colouringIndexEquiv, Equiv.refl_symm]
  exact Basis.piTensorProduct_apply _ c

/-- Coordinate tensors are the actual permutation module of position colourings. -/
def tensorColouringEquiv (I : Type) [Fintype I] (n : ℕ) :
    Representation.Equiv (tensorPermutationRep I (Fin n → ℂ))
      (permutationRep (Equiv.Perm I) (PositionColourings I (Fin n))) :=
  Representation.Equiv.mk (tensorColouringBasis I n).repr (by
    intro σ
    apply (tensorColouringBasis I n).ext
    intro c
    change (tensorColouringBasis I n).repr (tensorPermutationRep I (Fin n → ℂ) σ
      (tensorColouringBasis I n c)) = permutationRep _ _ σ
        ((tensorColouringBasis I n).repr (tensorColouringBasis I n c))
    rw [Basis.repr_self, permutationRep_single]
    have h : tensorPermutationRep I (Fin n → ℂ) σ (tensorColouringBasis I n c) =
        tensorColouringBasis I n (σ • c) := by
      rw [tensorColouringBasis_apply, tensorPermutationRep_tprod, tensorColouringBasis_apply]
      rfl
    rw [h, Basis.repr_self])

/-- Restriction identifies the block action on tensors with the block action on words. -/
def blockTensorColouringEquiv (a b n : ℕ) :
    Representation.Equiv (gridBlockTensorRep a b (Fin n → ℂ))
      (permutationRep (gridBlockGroup a b) (PositionColourings (Fin a × Fin b) (Fin n))) where
  toLinearEquiv := (tensorColouringEquiv (Fin a × Fin b) n).toLinearEquiv
  isIntertwining' σ := (tensorColouringEquiv (Fin a × Fin b) n).isIntertwining' σ.val

abbrev BlockColouringOrbits (a b n : ℕ) :=
  OrbitSpace (gridBlockGroup a b) (PositionColourings (Fin a × Fin b) (Fin n))

/-- A genuine monomial orbit basis for the original iterated symmetric power. -/
def plethysmOrbitEquiv (a b n : ℕ) :
    SymPow a (SymPow b (Fin n → ℂ)) ≃ₗ[ℂ] (BlockColouringOrbits a b n →₀ ℂ) :=
  (plethysmGridCoinvariantsEquiv a b (Fin n → ℂ)).trans
    ((coinvariantsLinearEquiv (blockTensorColouringEquiv a b n)).trans
      permutationCoinvariantsOrbitEquiv)

/-- The actual double coordinate monomial corresponds to its word orbit. -/
theorem plethysmOrbitEquiv_monomial (a b n : ℕ)
    (c : PositionColourings (Fin a × Fin b) (Fin n)) :
    plethysmOrbitEquiv a b n
      (symMonomial a (SymPow b (Fin n → ℂ))
        (fun i => symMonomial b (Fin n → ℂ) (fun j => Pi.basisFun ℂ (Fin n) (c (i, j))))) =
      Finsupp.single (orbitClass (G := gridBlockGroup a b) c) 1 := by
  change permutationCoinvariantsToOrbits
    (coinvariantsLinearEquiv (blockTensorColouringEquiv a b n)
      (plethysmToGridCoinvariants a b (Fin n → ℂ) _)) = _
  rw [plethysmToGridCoinvariants_monomial, coinvariantsLinearEquiv_mk]
  change orbitProjection ((tensorColouringBasis (Fin a × Fin b) n).repr
      (PiTensorProduct.tprod ℂ (fun p => Pi.basisFun ℂ (Fin n) (c p)))) = _
  rw [← tensorColouringBasis_apply, Basis.repr_self, orbitProjection_single]


def plethysmOrbitBasis (a b n : ℕ) :
    Basis (BlockColouringOrbits a b n) ℂ (SymPow a (SymPow b (Fin n → ℂ))) :=
  (Finsupp.basisSingleOne (R := ℂ)).map (plethysmOrbitEquiv a b n).symm

theorem plethysmOrbitBasis_apply (a b n : ℕ) (q : BlockColouringOrbits a b n) :
    plethysmOrbitBasis a b n q =
      symMonomial a (SymPow b (Fin n → ℂ))
        (fun i => symMonomial b (Fin n → ℂ) (fun j => Pi.basisFun ℂ (Fin n) (q.out (i, j)))) := by
  apply (plethysmOrbitEquiv a b n).injective
  rw [plethysmOrbitEquiv_monomial]
  change plethysmOrbitEquiv a b n ((plethysmOrbitEquiv a b n).symm (Finsupp.single q 1)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact congrArg (fun r => Finsupp.single r (1 : ℂ)) q.out_eq.symm

/-- The diagonal endomorphism with prescribed coordinate eigenvalues. -/
def coordinateDiagonal {n : ℕ} (z : Fin n → ℂ) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  (Pi.basisFun ℂ (Fin n)).constr ℂ (fun i => z i • Pi.basisFun ℂ (Fin n) i)

@[simp] theorem coordinateDiagonal_basis {n : ℕ} (z : Fin n → ℂ) (i : Fin n) :
    coordinateDiagonal z (Pi.basisFun ℂ (Fin n) i) = z i • Pi.basisFun ℂ (Fin n) i :=
  Basis.constr_basis _ _ _ _

/-- The true orbit basis is a weight basis for every diagonal endomorphism. -/
theorem plethysmOrbitBasis_eigen (a b n : ℕ) (z : Fin n → ℂ)
    (q : BlockColouringOrbits a b n) :
    symPowMap a (symPowMap b (coordinateDiagonal z)) (plethysmOrbitBasis a b n q) =
      (∏ p : Fin a × Fin b, z (q.out p)) • plethysmOrbitBasis a b n q := by
  rw [plethysmOrbitBasis_apply]
  simp only [symPowMap_symMonomial, coordinateDiagonal_basis]
  exact (gridMonomialMultilinear a b (Fin n → ℂ)).map_smul_univ
    (fun p => z (q.out p)) (fun p => Pi.basisFun ℂ (Fin n) (q.out p))

/-- The computed plethysm polynomial is the genuine orbit weight enumerator on diagonals. -/
theorem plethysmWeight_eval_orbit_sum (a b n : ℕ) (z : Fin n → ℂ) :
    Foulkes.Finite.weightEval z (Foulkes.Finite.plethysmWeight n b a) =
      ∑ q : BlockColouringOrbits a b n, ∏ p : Fin a × Fin b, z (q.out p) := by
  rw [← Foulkes.Finite.trace_plethysmWeight (Pi.basisFun ℂ (Fin n))
    (coordinateDiagonal z) z (coordinateDiagonal_basis z) b a]
  rw [LinearMap.trace_eq_matrix_trace ℂ (plethysmOrbitBasis a b n)]
  simp [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, plethysmOrbitBasis_eigen]


/-- Content is well defined on actual block orbits. -/
def blockOrbitContent (a b n : ℕ) (q : BlockColouringOrbits a b n) : Fin n → ℕ :=
  colouringContent q.out

@[simp] theorem blockOrbitContent_class (a b n : ℕ)
    (c : PositionColourings (Fin a × Fin b) (Fin n)) :
    blockOrbitContent a b n (orbitClass (G := gridBlockGroup a b) c) = colouringContent c := by
  obtain ⟨σ, hσ⟩ := Quotient.exact (Quotient.out_eq (orbitClass (G := gridBlockGroup a b) c))
  funext j
  change colouringContent ((orbitClass (G := gridBlockGroup a b) c).out) j = _
  rw [← hσ]
  exact colouringContent_smul σ.val c j

/-- Taking orbits commutes with restricting to a prescribed content. -/
def blockContentOrbitEquiv (a b n : ℕ) (lam : Fin n → ℕ) :
    {q : BlockColouringOrbits a b n // blockOrbitContent a b n q = lam} ≃
      OrbitSpace (gridBlockGroup a b) (ContentColourings (Fin a × Fin b) (Fin n) lam) :=
  Equiv.subtypeQuotientEquivQuotientSubtype
    (fun c : PositionColourings (Fin a × Fin b) (Fin n) => ∀ j, colouringContent c j = lam j)
    (fun q : BlockColouringOrbits a b n => blockOrbitContent a b n q = lam)
    (fun c => by
      change (∀ j, colouringContent c j = lam j) ↔
        blockOrbitContent a b n (orbitClass (G := gridBlockGroup a b) c) = lam
      rw [blockOrbitContent_class, funext_iff]) (by
      intro x y
      constructor
      · rintro ⟨σ, hσ⟩
        exact ⟨σ, congrArg Subtype.val hσ⟩
      · rintro ⟨σ, hσ⟩
        exact ⟨σ, Subtype.ext hσ⟩)

/-- The orbit weight enumerator uses genuine group orbits, each with coefficient 1. -/
def blockOrbitWeightPolynomial (a b n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ q : BlockColouringOrbits a b n,
    MvPolynomial.monomial (Foulkes.Finite.stripExponent (blockOrbitContent a b n q)) 1

theorem content_monomial_eval {I : Type} [Fintype I] {n : ℕ}
    (c : PositionColourings I (Fin n)) (z : Fin n → ℂ) :
    Foulkes.Finite.weightEval z
      (MvPolynomial.monomial (Foulkes.Finite.stripExponent (colouringContent c)) 1) =
      ∏ p : I, z (c p) := by
  simp only [Foulkes.Finite.weightEval, MvPolynomial.eval₂Hom_monomial,
    map_one, one_mul]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Foulkes.Finite.stripExponent_apply]
  rw [← Fintype.prod_fiberwise c (fun p => z (c p))]
  apply Finset.prod_congr rfl
  intro j _
  have hh (p : {p : I // c p = j}) : z (c p.val) = z j := congrArg z p.property
  simp only [hh, Finset.prod_const, Finset.card_univ, colouringContent, Nat.card_eq_fintype_card]

theorem blockOrbitWeightPolynomial_eval (a b n : ℕ) (z : Fin n → ℂ) :
    Foulkes.Finite.weightEval z (blockOrbitWeightPolynomial a b n) =
      ∑ q : BlockColouringOrbits a b n, ∏ p : Fin a × Fin b, z (q.out p) := by
  unfold blockOrbitWeightPolynomial
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro q _
  exact content_monomial_eval q.out z

/-- The computed weight polynomial equals the actual block-orbit enumerator. -/
theorem plethysmWeight_eq_blockOrbitWeightPolynomial (a b n : ℕ) :
    Foulkes.Finite.plethysmWeight n b a = blockOrbitWeightPolynomial a b n := by
  apply MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  apply MvPolynomial.funext
  intro z
  simp only [MvPolynomial.eval_map]
  exact (plethysmWeight_eval_orbit_sum a b n z).trans
    (blockOrbitWeightPolynomial_eval a b n z).symm

/-- Every monomial coefficient in the computed polynomial is an actual count of
block orbits on words with the specified contents. -/
theorem coeff_plethysmWeight_eq_block_orbits (a b n : ℕ) (lam : Fin n → ℕ) :
    (Foulkes.Finite.plethysmWeight n b a).coeff (Foulkes.Finite.stripExponent lam) =
      (Nat.card (OrbitSpace (gridBlockGroup a b)
        (ContentColourings (Fin a × Fin b) (Fin n) lam)) : ℤ) := by
  rw [plethysmWeight_eq_blockOrbitWeightPolynomial, blockOrbitWeightPolynomial]
  rw [← Nat.card_congr (blockContentOrbitEquiv a b n lam)]
  simp [MvPolynomial.coeff_monomial, Foulkes.Finite.stripExponent_inj,
    Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm]


/-- The shifted alternating coefficient checked by the executable is exactly the
integral block-orbit Jacobi–Trudi transform of the actual character. -/
theorem alternantCoefficient_eq_blockOrbitAlternant (a b n : ℕ) (lam : Fin n → ℕ) :
    Foulkes.Finite.alternantCoefficient n b a
      (fun i => lam i + Foulkes.Finite.weightStaircase n i) = blockOrbitAlternant a b lam := by
  unfold Foulkes.Finite.alternantCoefficient Foulkes.Finite.stripAlternant blockOrbitAlternant
  simp only [Finset.mul_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_mul_monomial']
  apply Finset.sum_congr rfl
  intro σ _
  have hcond :
      Foulkes.Finite.stripExponent (fun i => Foulkes.Finite.weightStaircase n (σ i)) ≤
        Foulkes.Finite.stripExponent (fun i => lam i + Foulkes.Finite.weightStaircase n i) ↔
      ∀ i, 0 ≤ jacobiTrudiContent lam σ i := by
    change (∀ i, Foulkes.Finite.stripExponent
      (fun j => Foulkes.Finite.weightStaircase n (σ j)) i ≤
        Foulkes.Finite.stripExponent
          (fun j => lam j + Foulkes.Finite.weightStaircase n j) i) ↔ _
    simp only [Foulkes.Finite.stripExponent_apply]
    constructor
    · intro h i
      have hi := i.isLt
      have hs := (σ i).isLt
      have hh := h i
      dsimp [Foulkes.Finite.weightStaircase, jacobiTrudiContent] at *
      omega
    · intro h i
      have hi := i.isLt
      have hs := (σ i).isLt
      have hh := h i
      dsimp [Foulkes.Finite.weightStaircase, jacobiTrudiContent] at *
      omega
  have hdiff :
      Foulkes.Finite.stripExponent (fun i => lam i + Foulkes.Finite.weightStaircase n i) -
        Foulkes.Finite.stripExponent (fun i => Foulkes.Finite.weightStaircase n (σ i)) =
      Foulkes.Finite.stripExponent (fun i => (jacobiTrudiContent lam σ i).toNat) := by
    ext i
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Foulkes.Finite.stripExponent_apply]
    have hi := i.isLt
    have hs := (σ i).isLt
    dsimp [Foulkes.Finite.weightStaircase, jacobiTrudiContent]
    omega
  simp only [hcond, hdiff, coeff_plethysmWeight_eq_block_orbits]
  split <;> simp [mul_comm]

/-- Exact numerical/representation bridge for the executable's alternating coefficients. -/
theorem alternantCoefficient_eq_actual_characterPairing (a b n : ℕ) (lam : Fin n → ℕ) :
    (Foulkes.Finite.alternantCoefficient n b a
      (fun i => lam i + Foulkes.Finite.weightStaircase n i) : ℂ) =
    characterPairing (inducedTrivial (gridBlockGroup a b)).ρ.character
      (jacobiTrudiYoungCharacter (Fin a × Fin b) lam) := by
  rw [alternantCoefficient_eq_blockOrbitAlternant, block_jacobiTrudi_characterPairing]

end
end OAI.Problem346.FiniteCharacter
