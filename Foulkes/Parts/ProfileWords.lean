import Foulkes.Parts.OrbitSigma
import Foulkes.Parts.TriangularDetect
import Foulkes.Parts.CenteredEquivariance
import Foulkes.Highest.MarkedColumn

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite OAI.Problem346.FiniteCharacter
open OAI.Problem346.FiniteCharacter.Highest

noncomputable section

variable {J : Type} [Fintype J] {t : ℕ}

abbrev ProfileSlots (a b : J → ℕ) := Σ j, Fin (a j) × Fin (b j)

abbrev ProfileAlphabet (t : ℕ) (b : J → ℕ) := Σ j, InnerWeights t (b j)

abbrev ProfilePolynomial (t : ℕ) (b : J → ℕ) := MvPolynomial (ProfileAlphabet t b) ℂ

def profilePositionGroup (a b : J → ℕ) : Subgroup (Equiv.Perm (ProfileSlots a b)) :=
  sigmaPositionGroup (fun j => gridBlockGroup (a j) (b j))

theorem orbitPolynomial_profilePositionGroup (a b : J → ℕ) (t : ℕ) :
    orbitPolynomial (profilePositionGroup a b) t = ∏ j, plethysmWeight t (b j) (a j) := by
  rw [profilePositionGroup, orbitPolynomial_sigmaGroup]
  apply prod_congr rfl
  intro j _
  exact (plethysmWeight_eq_blockOrbitWeightPolynomial (a j) (b j) t).symm

def localExponent {s : ℕ} (w : PositionColourings (Fin s) (Fin t)) : InnerWeights t s :=
  ⟨colouringContent w, mem_piAntidiag.2 ⟨by rw [colouringContent_total, Fintype.card_fin],by simp⟩⟩

private theorem localExponent_smul {s : ℕ} (g : Equiv.Perm (Fin s))
    (w : PositionColourings (Fin s) (Fin t)) : localExponent (g • w) = localExponent w :=
  Subtype.ext (funext (colouringContent_smul g w))

/-- A tagged monomial for the contents of all rows of a word. -/
def profileMonomial {a b : J → ℕ}
    (w : PositionColourings (ProfileSlots a b) (Fin t)) : ProfilePolynomial t b :=
  ∏ j : J, ∏ i : Fin (a j), X ⟨j,localExponent (fun k : Fin (b j) => w ⟨j,(i,k)⟩)⟩

theorem profileMonomial_invariant {a b : J → ℕ} (g : profilePositionGroup a b)
    (w : PositionColourings (ProfileSlots a b) (Fin t)) :
    profileMonomial (g.val • w) = profileMonomial w := by
  obtain ⟨h,hg⟩ := g.property
  rw [← hg]
  unfold profileMonomial
  apply prod_congr rfl
  intro j _
  obtain ⟨σ,τ,hj⟩ := grid_block_decompose (h j)
  have hp (i : Fin (a j)) (k : Fin (b j)) : ((sigmaPositionAction (fun j => gridBlockGroup (a j) (b j)) h) • w)
      ⟨j,(i,k)⟩ = w ⟨j,(σ.symm i,(τ i).symm k)⟩ := by
    change w ⟨j,(h j).val.symm (i,k)⟩ = _
    rw [hj]
    rfl
  have hlocal (i : Fin (a j)) :
      localExponent (fun k : Fin (b j) =>
        ((sigmaPositionAction (fun j => gridBlockGroup (a j) (b j)) h) • w) ⟨j,(i,k)⟩) =
      localExponent (fun k : Fin (b j) => w ⟨j,(σ.symm i,k)⟩) := by
    simp_rw [hp]
    exact localExponent_smul (τ i) (fun k : Fin (b j) => w ⟨j,(σ.symm i,k)⟩)
  simp_rw [hlocal]
  exact Equiv.prod_comp σ.symm (fun i => (X ⟨j,localExponent (fun k : Fin (b j) => w ⟨j,(i,k)⟩)⟩ :
    ProfilePolynomial t b))

private theorem localExponent_monomial {s : ℕ} (w : PositionColourings (Fin s) (Fin t)) :
    (monomial (stripExponent (localExponent w).val) (1 : ℂ)) = ∏ p, X (w p) := by
  simp only [X, ← monomial_sum_one]
  congr 2
  ext j
  simp only [stripExponent_apply, localExponent, Finsupp.finsetSum_apply, Finsupp.single_apply,
    colouringContent_count]
  exact sum_congr rfl (fun i _ => by by_cases h : w i = j <;> simp [h])

theorem coordinateAction_localExponent {s : ℕ} (A : Matrix (Fin t) (Fin t) ℂ)
    (w : PositionColourings (Fin s) (Fin t)) :
    coordinateAction A (monomial (stripExponent (localExponent w).val) 1) =
      ∑ u : PositionColourings (Fin s) (Fin t), C (colourChangeKernel A u w) *
        monomial (stripExponent (localExponent u).val) 1 := by
  simp only [localExponent_monomial, coordinateAction, map_prod, aeval_X]
  rw [Fintype.prod_sum]
  let E : (Fin s → Fin t) ≃ PositionColourings (Fin s) (Fin t) := Equiv.refl _
  refine Fintype.sum_equiv E (fun u => ∏ p, C (A (u p) (w p)) * X (u p))
    (fun u => C (colourChangeKernel A u w) * ∏ p, X (u p)) (fun u => ?_)
  change (∏ p, C (A (u p) (w p)) * X (u p)) = C (colourChangeKernel A u w) * ∏ p, X (u p)
  rw [prod_mul_distrib, colourChangeKernel, map_prod]

private def tagMonomialLift (b : J → ℕ) (j : J) :
    MvPolynomial (Fin t) ℂ →ₗ[ℂ] ProfilePolynomial t b :=
  ∑ m : InnerWeights t (b j), (lcoeff ℂ (stripExponent m.val)).smulRight (X ⟨j,m⟩)

omit [Fintype J] in
private theorem tagMonomialLift_inner (b : J → ℕ) (j : J) (e : InnerWeights t (b j)) :
    tagMonomialLift b j (monomial (stripExponent e.val) 1) = X ⟨j,e⟩ := by
  simp only [tagMonomialLift, LinearMap.sum_apply, LinearMap.smulRight_apply, lcoeff_apply,
    coeff_monomial, stripExponent_inj]
  rw [sum_eq_single e]
  · simp
  · intro u _ hu
    rw [ite_eq_right (Ne.symm (show u.val ≠ e.val from fun h => hu (Subtype.ext h))), zero_smul]
  · simp

/-- Apply a common matrix to the coordinates of every tagged homogeneous alphabet. -/
def profileCoordinateAction (b : J → ℕ) (A : Matrix (Fin t) (Fin t) ℂ) :
    ProfilePolynomial t b →ₐ[ℂ] ProfilePolynomial t b :=
  aeval (fun e => tagMonomialLift b e.1 (coordinateAction A (monomial (stripExponent e.2.val) 1)))

omit [Fintype J] in
theorem profileCoordinateAction_localExponent (b : J → ℕ) (j : J) (A : Matrix (Fin t) (Fin t) ℂ)
    (w : PositionColourings (Fin (b j)) (Fin t)) :
    profileCoordinateAction b A (X ⟨j,localExponent w⟩) =
      ∑ u : PositionColourings (Fin (b j)) (Fin t), C (colourChangeKernel A u w) * X ⟨j,localExponent u⟩ := by
  rw [profileCoordinateAction, aeval_X, coordinateAction_localExponent, map_sum]
  apply sum_congr rfl
  intro u _
  rw [C_mul', map_smul, tagMonomialLift_inner, smul_eq_C_mul]

/-- The tagged chart intertwines the genuine position-word matrix substitution. -/
theorem profileCoordinateAction_monomial {a b : J → ℕ} (A : Matrix (Fin t) (Fin t) ℂ)
    (w : PositionColourings (ProfileSlots a b) (Fin t)) :
    profileCoordinateAction b A (profileMonomial w) =
      ∑ u : PositionColourings (ProfileSlots a b) (Fin t),
        C (colourChangeKernel A u w) * profileMonomial u := by
  unfold profileMonomial
  simp only [map_prod, profileCoordinateAction_localExponent]
  simp_rw [Fintype.prod_sum]
  let E : (∀ j, Fin (a j) → PositionColourings (Fin (b j)) (Fin t)) ≃
      PositionColourings (ProfileSlots a b) (Fin t) :=
    { toFun := fun f p => f p.1 p.2.1 p.2.2
      invFun := fun u j i k => u ⟨j,(i,k)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv E _ _ (fun u => ?_)
  simp only [prod_mul_distrib, ← map_prod, colourChangeKernel]
  have hprod : (∏ j : J, ∏ i : Fin (a j), ∏ p : Fin (b j), A (u j i p) (w ⟨j,(i,p)⟩)) =
      ∏ p : ProfileSlots a b, A (u p.1 p.2.1 p.2.2) (w p) := by
    rw [Fintype.prod_sigma]
    apply prod_congr rfl
    intro j _
    exact (Fintype.prod_prod_type' (f := fun i p => A (u j i p) (w ⟨j,(i,p)⟩))).symm
  rw [hprod]
  rfl

end
end Foulkes.FixedScale.Parts
