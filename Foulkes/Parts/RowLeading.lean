import Foulkes.Parts.Multisymmetric
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial

noncomputable section

private def AgreeLeading {R : Type*} [CommSemiring R] (d : ℕ) (p q : Polynomial R) : Prop :=
  p.natDegree ≤ d ∧ q.natDegree ≤ d ∧ p.coeff d = q.coeff d

private theorem AgreeLeading.mul {R : Type*} [CommSemiring R] {d e : ℕ}
    {p p' q q' : Polynomial R} (hp : AgreeLeading d p p') (hq : AgreeLeading e q q') :
    AgreeLeading (d + e) (p * q) (p' * q') := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1),
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp.2.1 hq.2.1), ?_⟩
  rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp.1 hq.1,
    Polynomial.coeff_mul_add_eq_of_natDegree_le hp.2.1 hq.2.1, hp.2.2, hq.2.2]

private theorem AgreeLeading.pow {R : Type*} [CommSemiring R] {d : ℕ}
    {p q : Polynomial R} (h : AgreeLeading d p q) (n : ℕ) : AgreeLeading (d * n) (p ^ n) (q ^ n) := by
  induction n with
  | zero => simp [AgreeLeading]
  | succ n ih => rw [pow_succ, pow_succ, Nat.mul_succ]; exact ih.mul h

private theorem AgreeLeading.prod {ι R : Type*} [CommSemiring R] (s : Finset ι)
    (d : ι → ℕ) (p q : ι → Polynomial R) (h : ∀ i ∈ s, AgreeLeading (d i) (p i) (q i)) :
    AgreeLeading (∑ i ∈ s, d i) (∏ i ∈ s, p i) (∏ i ∈ s, q i) := by
  induction s using Finset.induction with
  | empty => simp [AgreeLeading]
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

private theorem agreeLeading_aeval_monomial {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (w : σ → ℕ) (P Q : σ → Polynomial S) (h : ∀ i, AgreeLeading (w i) (P i) (Q i))
    (e : σ →₀ ℕ) (r : R) :
    AgreeLeading (e.weight w) (aeval P (monomial e r)) (aeval Q (monomial e r)) := by
  simp only [aeval_monomial, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  have hC : AgreeLeading 0 (algebraMap R (Polynomial S) r) (algebraMap R (Polynomial S) r) := by
    simp [AgreeLeading, Polynomial.algebraMap_apply]
  have hP := AgreeLeading.prod e.support (fun i => e i • w i) (fun i => P i ^ e i) (fun i => Q i ^ e i)
    (fun i _ => by
      change AgreeLeading (e i * w i) (P i ^ e i) (Q i ^ e i)
      rw [Nat.mul_comm]
      exact (h i).pow (e i))
  simpa only [zero_add] using hC.mul hP

private theorem aeval_coeff_eq_of_agreeLeading {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] (w : σ → ℕ) (P Q : σ → Polynomial S) (h : ∀ i, AgreeLeading (w i) (P i) (Q i))
    (p : MvPolynomial σ R) (d : ℕ) (hd : ∀ e ∈ p.support, e.weight w ≤ d) :
    (aeval P p).coeff d = (aeval Q p).coeff d := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Polynomial.finsetSum_coeff]
  apply sum_congr rfl
  intro e he
  have H := agreeLeading_aeval_monomial w P Q h e (p.coeff e)
  obtain hn | hn := lt_or_eq_of_le (hd e he)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (H.1.trans_lt hn),
      Polynomial.coeff_eq_zero_of_natDegree_lt (H.2.1.trans_lt hn)]
  · rw [← hn]
    exact H.2.2

variable {L : Type*} [Field L] {n t : ℕ}

def rowWeight (j : Fin n) (p : Fin n × Fin t) : ℕ := if p.1 = j then 1 else 0

/-- Scale a distinguished row by a formal variable. -/
def scaleRow (j : Fin n) : RowPolynomial L n t →ₐ[L] Polynomial (RowPolynomial L n t) :=
  aeval (fun p : Fin n × Fin t => Polynomial.C (X p) * Polynomial.X ^ rowWeight j p)

/-- Contribution at degree d in the distinguished row. -/
def rowDegreePart (j : Fin n) (d : ℕ) (p : RowPolynomial L n t) : RowPolynomial L n t :=
  (scaleRow j p).coeff d

theorem scaleRow_monomial (j : Fin n) (e : Fin n × Fin t →₀ ℕ) (c : L) :
    scaleRow j (monomial e c) = Polynomial.C (monomial e c) * Polynomial.X ^ (e.weight (rowWeight j)) := by
  rw [scaleRow, aeval_monomial, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  change Polynomial.C (C c) * (∏ p ∈ e.support,
    (Polynomial.C (X p) * Polynomial.X ^ rowWeight j p) ^ e p) = _
  simp_rw [mul_pow, ← map_pow, ← pow_mul]
  rw [prod_mul_distrib, ← map_prod Polynomial.C, prod_pow_eq_pow_sum, ← mul_assoc, ← map_mul]
  congr 1
  · rw [monomial_eq, Finsupp.prod]
  · apply congrArg (fun z : ℕ => (Polynomial.X : Polynomial (RowPolynomial L n t)) ^ z)
    apply sum_congr rfl
    intro p _
    change rowWeight j p * e p = e p * rowWeight j p
    exact Nat.mul_comm _ _

theorem rowDegreePart_eq_weightedHomogeneousComponent (j : Fin n) (d : ℕ) (p : RowPolynomial L n t) :
    rowDegreePart j d p = weightedHomogeneousComponent (rowWeight j) d p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [rowDegreePart, scaleRow_monomial, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial,
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial (rowWeight j) e c rfl)]
    simp only [eq_comm]
  | add p q hp hq =>
    simpa only [rowDegreePart, map_add, Polynomial.coeff_add] using congrArg₂ (· + ·) hp hq

theorem rowDegreePart_eq_zero_iff (j : Fin n) (d : ℕ) (p : RowPolynomial L n t)
    (hd : ∀ e ∈ p.support, e.weight (rowWeight j) ≤ d) :
    rowDegreePart j d p = 0 ↔ ∀ e ∈ p.support, e.weight (rowWeight j) < d := by
  rw [rowDegreePart_eq_weightedHomogeneousComponent]
  constructor
  · intro h e he
    refine lt_of_le_of_ne (hd e he) (fun hEq => ?_)
    have hi := congrArg (fun z : RowPolynomial L n t => z.coeff e) h
    rw [coeff_weightedHomogeneousComponent, ite_eq_left hEq] at hi
    exact (mem_support_iff.1 he) hi
  · intro h
    apply weightedHomogeneousComponent_eq_zero'
    exact fun e he => (h e he).ne

/-- Translate only the other rows. -/
def translateOtherRows (j : Fin n) (c : Fin t → L) : RowPolynomial L n t →ₐ[L] RowPolynomial L n t :=
  aeval (fun p : Fin n × Fin t => X p + if p.1 = j then 0 else C (c p.2))

theorem rowDegreePart_translateOtherRows (j : Fin n) (d : ℕ) (c : Fin t → L)
    (p : RowPolynomial L n t) :
    rowDegreePart j d (translateOtherRows j c p) = translateOtherRows j c (rowDegreePart j d p) := by
  have H : (scaleRow (L := L) (t := t) j).comp (translateOtherRows j c) =
      ((Polynomial.mapAlgHom (translateOtherRows j c))).comp (scaleRow j) := by
    apply algHom_ext
    intro x
    by_cases hx : x.1 = j
    · simp [AlgHom.comp_apply, scaleRow, translateOtherRows, rowWeight, hx]
    · simp [AlgHom.comp_apply, scaleRow, translateOtherRows, rowWeight, hx]
  have he := DFunLike.congr_fun H p
  change scaleRow j (translateOtherRows j c p) = Polynomial.map (translateOtherRows j c).toRingHom (scaleRow j p) at he
  simp only [rowDegreePart, he, Polynomial.coeff_map]
  rfl

/-- The top row-degree coefficient ignores the translation in that row and
transforms by translation in all other rows. -/
theorem topRowPart_translates_other_rows (j : Fin n) (d : ℕ) (c : Fin t → L)
    (p : RowPolynomial L n t) (hd : ∀ e ∈ p.support, e.weight (rowWeight j) ≤ d) :
    rowDegreePart j d (translateRows (fun i => C (c i)) p) =
      translateOtherRows j c (rowDegreePart j d p) := by
  rw [← rowDegreePart_translateOtherRows]
  let P (x : Fin n × Fin t) := Polynomial.C (X x : RowPolynomial L n t) *
    Polynomial.X ^ rowWeight j x + Polynomial.C (C (c x.2))
  let Q (x : Fin n × Fin t) := Polynomial.C (X x : RowPolynomial L n t) *
    Polynomial.X ^ rowWeight j x + if x.1 = j then 0 else Polynomial.C (C (c x.2))
  have hP : (scaleRow j).comp (translateRows (fun i => C (c i))) = aeval P := by
    apply algHom_ext
    intro x
    simp [scaleRow, translateRows, P]
  have hQ : (scaleRow j).comp (translateOtherRows j c) = aeval Q := by
    apply algHom_ext
    intro x
    by_cases hx : x.1 = j <;> simp [scaleRow, translateOtherRows, Q, hx]
  have h (x : Fin n × Fin t) : AgreeLeading (rowWeight j x) (P x) (Q x) := by
    have hk : (Polynomial.C (X x : RowPolynomial L n t) * Polynomial.X ^ rowWeight j x).natDegree ≤ rowWeight j x :=
      Polynomial.natDegree_C_mul_X_pow_le _ _
    by_cases hx : x.1 = j
    · simp only [P, Q, hx, ite_true, add_zero]
      refine ⟨Polynomial.natDegree_add_le_of_degree_le hk (by simp), hk, ?_⟩
      simp [rowWeight, hx, Polynomial.coeff_add, Polynomial.coeff_C]
    · have hk' : (P x).natDegree ≤ rowWeight j x :=
        Polynomial.natDegree_add_le_of_degree_le hk (by simp)
      simpa only [Q, hx, ite_false, P] using (show AgreeLeading (rowWeight j x) (P x) (P x) from ⟨hk',hk',rfl⟩)
  change ((scaleRow j).comp (translateRows (fun i => C (c i))) p).coeff d =
    ((scaleRow j).comp (translateOtherRows j c) p).coeff d
  rw [hP, hQ]
  exact aeval_coeff_eq_of_agreeLeading (rowWeight j) P Q h p d hd

/-- The leading component in one row of a translation-invariant polynomial
is invariant under translation of the remaining rows. -/
theorem topRowPart_invariant_other_rows (j : Fin n) (d : ℕ) (c : Fin t → L)
    (p : RowPolynomial L n t) (hd : ∀ e ∈ p.support, e.weight (rowWeight j) ≤ d)
    (hp : translateRows (fun i => C (c i)) p = p) :
    translateOtherRows j c (rowDegreePart j d p) = rowDegreePart j d p := by
  rw [← topRowPart_translates_other_rows j d c p hd, hp]

end
end Foulkes.FixedScale.Parts
