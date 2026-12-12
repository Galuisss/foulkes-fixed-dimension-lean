import Foulkes.Parts.Multisymmetric
import Foulkes.Parts.PartIndex
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial

noncomputable section

variable {L : Type*} [Field L] [CharZero L]
variable {n t B : ℕ}

omit [CharZero L] in
private theorem aeval_monomial_multigrade {σ τ M : Type*} [AddCommMonoid M]
    (w : σ → M) (v : τ → M) (P : σ → MvPolynomial τ L)
    (hP : ∀ i, (P i).IsWeightedHomogeneous v (w i)) (d : σ →₀ ℕ) (r : L) :
    (aeval P (monomial d r)).IsWeightedHomogeneous v (d.weight w) := by
  rw [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod]
  apply IsWeightedHomogeneous.C_mul
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [map_pow, aeval_X]
  exact IsWeightedHomogeneous.prod _ _ _ (fun i _ => (hP i).pow (d i))

omit [CharZero L] in
/-- A substitution of weighted homogeneous values commutes with every degree projection. -/
theorem aeval_weightedHomogeneousComponent {σ τ M : Type*} [AddCommMonoid M]
    (w : σ → M) (v : τ → M) (P : σ → MvPolynomial τ L)
    (hP : ∀ i, (P i).IsWeightedHomogeneous v (w i)) (m : M) (q : MvPolynomial σ L) :
    aeval P (weightedHomogeneousComponent w m q) =
      weightedHomogeneousComponent v m (aeval P q) := by
  induction q using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w d r rfl),
      weightedHomogeneousComponent_of_mem (aeval_monomial_multigrade w v P hP d r)]
    split <;> simp
  | add p q hp hq => simp only [map_add, hp, hq]

omit [CharZero L] in
theorem exists_weighted_lift_of_aeval {σ τ M : Type*} [AddCommMonoid M]
    (w : σ → M) (v : τ → M) (P : σ → MvPolynomial τ L)
    (hP : ∀ i, (P i).IsWeightedHomogeneous v (w i)) (m : M) (q : MvPolynomial τ L)
    (hq : q.IsWeightedHomogeneous v m) (h : ∃ p : MvPolynomial σ L, aeval P p = q) :
    ∃ p : MvPolynomial σ L, p.IsWeightedHomogeneous w m ∧ aeval P p = q := by
  obtain ⟨p, hp⟩ := h
  refine ⟨weightedHomogeneousComponent w m p, weightedHomogeneousComponent_isWeightedHomogeneous m p, ?_⟩
  rw [aeval_weightedHomogeneousComponent w v P hP m p, hp, hq.weightedHomogeneousComponent_same]

/-- Column multidegree of an individual row variable. -/
def columnWeight (n t : ℕ) (p : Fin n × Fin t) : Fin t →₀ ℕ := Finsupp.single p.2 1

private theorem finsupp_weight_single_eq_self (d : Fin t →₀ ℕ) :
    d.weight (fun i => Finsupp.single i 1) = d := by
  rw [Finsupp.weight_apply]
  simp only [Finsupp.smul_single, nsmul_eq_mul, mul_one]
  exact Finsupp.sum_single d

omit [CharZero L] in
theorem rowMonomial_isMultihomogeneous (j : Fin n) (e : Fin t →₀ ℕ) :
    (rowMonomial (K := L) j e).IsWeightedHomogeneous (columnWeight n t) e := by
  unfold rowMonomial
  rw [rename_eq_aeval]
  have h := aeval_monomial_multigrade
    (fun i => Finsupp.single i 1) (columnWeight n t) (fun i => X (j,i))
    (fun i => isWeightedHomogeneous_X L (columnWeight n t) (j,i)) e (1 : L)
  rw [finsupp_weight_single_eq_self] at h
  exact h

omit [CharZero L] in
theorem rowPowerSum_isMultihomogeneous (n : ℕ) (e : Fin t →₀ ℕ) :
    (rowPowerSum (K := L) n e).IsWeightedHomogeneous (columnWeight n t) e := by
  apply IsWeightedHomogeneous.sum
  exact fun j _ => rowMonomial_isMultihomogeneous j e

omit [CharZero L] in
theorem centerRows_X_isMultihomogeneous (p : Fin n × Fin t) :
    (centerRows (L := L) n t (X p)).IsWeightedHomogeneous (columnWeight n t) (columnWeight n t p) := by
  rw [centerRows, aeval_X]
  refine (isWeightedHomogeneous_X L (columnWeight n t) p).sub ((IsWeightedHomogeneous.sum _ _ _ ?_).C_mul _)
  exact fun j _ => isWeightedHomogeneous_X L (columnWeight n t) (j,p.2)

/-- Evaluation of a formal nonsingleton letter at the corresponding centered power sum. -/
def centeredPowerSum (n t B : ℕ) (e : PartIndex t 2 B) : RowPolynomial L n t :=
  centerRows n t (rowPowerSum n e.val)

omit [CharZero L] in
theorem centeredPowerSum_isMultihomogeneous (e : PartIndex t 2 B) :
    (centeredPowerSum (L := L) n t B e).IsWeightedHomogeneous (columnWeight n t) e.val := by
  let w := columnWeight n t
  let P (p : Fin n × Fin t) := centerRows (L := L) n t (X p)
  have hP (p : Fin n × Fin t) : (P p).IsWeightedHomogeneous w (w p) :=
    centerRows_X_isMultihomogeneous p
  have h : aeval P = centerRows (L := L) n t := by
    apply algHom_ext
    intro p
    rw [aeval_X]
  rw [centeredPowerSum, ← h, ← (rowPowerSum_isMultihomogeneous (L := L) n e.val).weightedHomogeneousComponent_same]
  rw [aeval_weightedHomogeneousComponent w w P hP]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

/-- Translation and row-permutation invariants lift to the prescribed column
multidegree in the polynomial algebra of nonsingleton letters. -/
theorem centered_rowInvariant_exists_multigraded_lift (hn : 0 < n) (p : RowPolynomial L n t)
    (μ : Fin t →₀ ℕ) (hμ : p.IsWeightedHomogeneous (columnWeight n t) μ)
    (hinv : ∀ σ : Equiv.Perm (Fin n), rename (rowPermutation σ) p = p)
    (htrans : ∀ v : Fin t → L, translateRows (fun i => C (v i)) p = p)
    (hB : p.totalDegree ≤ B) :
    ∃ q : MvPolynomial (PartIndex t 2 B) L,
      q.IsWeightedHomogeneous (fun e => e.val) μ ∧ aeval (centeredPowerSum n t B) q = p := by
  have hp := centered_rowInvariant_mem_adjoin hn p B hinv htrans hB
  have he : {q : RowPolynomial L n t | ∃ d : Fin t →₀ ℕ, 2 ≤ d.degree ∧ d.degree ≤ B ∧
      q = centerRows n t (rowPowerSum n d)} = Set.range (centeredPowerSum (L := L) n t B) := by
    ext q
    constructor
    · rintro ⟨d,h₂,hB',rfl⟩
      exact ⟨⟨d,h₂,hB'⟩,rfl⟩
    · rintro ⟨e,rfl⟩
      exact ⟨e.val,e.property.1,e.property.2,rfl⟩
  let F : MvPolynomial (PartIndex t 2 B) L →ₐ[L] RowPolynomial L n t := aeval (centeredPowerSum n t B)
  have hF : p ∈ F.range := by
    change p ∈ (aeval (centeredPowerSum (L := L) n t B)).range
    rw [aeval_range, ← he]
    exact hp
  exact exists_weighted_lift_of_aeval _ _ _ (fun e => centeredPowerSum_isMultihomogeneous e) μ p hμ
    ((AlgHom.mem_range F).1 hF)

end
end Foulkes.FixedScale.Parts
