/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Vendored by Foulkes from Tau Ceti commit eae3d0281f10c1d28b98a69ddeecec5e0144efb2.
This excerpt contains the lowering identity from LinearAlgebra/Vandermonde.lean
and its auxiliary lemmas from LinearAlgebra/Determinant/Basic.lean and
RingTheory/Polynomial/Pochhammer.lean. Imports, auxiliary visibility, and the
coefficient-ring hypotheses were adapted to Foulkes's Mathlib version.
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.Polynomial.Pochhammer

public section

open Polynomial

/-- Shifting the argument of a falling factorial by one strips off its leading linear factor:
the degree `m + 1` falling factorial at `x + 1` is `(x + 1)` times the degree `m` one at `x`. -/
private theorem descPochhammer_succ_eval_add_one {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    (descPochhammer R (m + 1)).eval (x + 1) = (x + 1) * (descPochhammer R m).eval x := by
  rw [descPochhammer_succ_left,eval_mul,eval_X,eval_comp,eval_sub,eval_X,eval_one,
    add_sub_cancel_right]


namespace Matrix

/-- **Jacobi's formula for a determinant, in row form.**  Rescale one row of a matrix entry by
entry along a fixed vector of factors, and sum the resulting determinants over the rows: the
answer is the determinant multiplied by the total of the factors. -/
private theorem sum_det_updateRow_mul_row {ι : Type*} [DecidableEq ι] [Fintype ι] {R : Type*} [CommRing R]
    (A : Matrix ι ι R) (d : ι → R) :
    (∑ k, (A.updateRow k fun j => d j * A k j).det) = (∑ j, d j) * A.det := by
  have key (k : ι) : (A.updateRow k fun j => d j * A k j).det
      = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : R) * (d (σ⁻¹ k) * ∏ i, A (σ i) i) := by
    rw [det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hterm (i : ι) : (A.updateRow k fun j => d j * A k j) (σ i) i
        = (if i = σ⁻¹ k then d i else 1) * A (σ i) i := by
      rcases eq_or_ne i (σ⁻¹ k) with rfl | h
      · simp [updateRow_apply]
      · have hk : σ i ≠ k := fun hc => h (by rw [← hc]; simp)
        rw [updateRow_apply, ite_eq_right hk, ite_eq_right h, one_mul]
    rw [Finset.prod_congr rfl fun i _ => hterm i, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ (σ⁻¹ k) d]
    simp
  rw [Finset.sum_congr rfl fun k _ => key k, Finset.sum_comm, det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul, Equiv.sum_comp (σ⁻¹ : Equiv.Perm ι) d]
  ring

end Matrix

namespace TauCeti

open Finset Matrix Polynomial

private theorem det_vandermonde_eq_det_descPochhammer {R : Type*} [CommRing R] [IsDomain R]
    (m : ℕ) (y : Fin m → R) :
    (Matrix.vandermonde y).det
      = (Matrix.of fun i j : Fin m => (descPochhammer R (j : ℕ)).eval (y i)).det :=
  Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde y
    (fun j => descPochhammer R (j : ℕ)) (fun j => descPochhammer_natDegree R (j : ℕ))
    (fun j => monic_descPochhammer R (j : ℕ))

private theorem det_vandermonde_update_sub_one {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (y : Fin m → R) (i : Fin m) :
    (Matrix.vandermonde (Function.update y i (y i - 1))).det
      = ((Matrix.of fun k j : Fin m => (descPochhammer R (j : ℕ)).eval (y k)).updateRow i
          fun j : Fin m => (descPochhammer R (j : ℕ)).eval (y i - 1)).det := by
  classical
  rw [det_vandermonde_eq_det_descPochhammer]
  congr 1
  ext k j
  rcases eq_or_ne k i with rfl | h
  · simp
  · simp [Matrix.updateRow_ne h, Function.update_of_ne h]

/-- **The lowering identity for Vandermonde determinants.**  Lowering a single node by one and
weighting by that node, then summing over the nodes, multiplies the Vandermonde determinant by the
total of the nodes less `0 + 1 + ⋯ + (m - 1)`. -/
theorem sum_mul_det_vandermonde_update_sub_one {R : Type*} [CommRing R] [IsDomain R] {m : ℕ} (y : Fin m → R) :
    (∑ i, y i * (Matrix.vandermonde (Function.update y i (y i - 1))).det)
      = ((∑ i, y i) - ∑ i : Fin m, ((i : ℕ) : R)) * (Matrix.vandermonde y).det := by
  classical
  set N : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun k j : Fin m => (descPochhammer R (j : ℕ)).eval (y k) with hNdef
  have hdet : (Matrix.vandermonde y).det = N.det := det_vandermonde_eq_det_descPochhammer m y
  have key : ∀ i : Fin m, y i * (Matrix.vandermonde (Function.update y i (y i - 1))).det
      = y i * N.det - (N.updateRow i fun j : Fin m => ((j : ℕ) : R) * N i j).det := by
    intro i
    have hrow : (y i • fun j : Fin m => (descPochhammer R (j : ℕ)).eval (y i - 1))
        = (y i • N i) - fun j : Fin m => ((j : ℕ) : R) * N i j := by
      funext j
      -- the left shift `x · (x - 1)^{underline j} = x^{underline (j+1)}` …
      have hleft : (descPochhammer R ((j : ℕ) + 1)).eval (y i)
          = y i * (descPochhammer R (j : ℕ)).eval (y i - 1) := by
        simpa using descPochhammer_succ_eval_add_one (j : ℕ) (y i - 1)
      -- … against the trailing factor `x^{underline (j+1)} = x^{underline j} · (x - j)`
      have hright := descPochhammer_succ_eval (S := R) (j : ℕ) (y i)
      simp only [hNdef, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      rw [← hleft, hright]
      ring
    -- the determinant is alternating in the rows, so the difference of rows splits it in two
    have hsplit : (N.updateRow i ((y i • N i) - fun j : Fin m => ((j : ℕ) : R) * N i j)).det
        = (N.updateRow i (y i • N i)).det
          - (N.updateRow i fun j : Fin m => ((j : ℕ) : R) * N i j).det :=
      Matrix.detRowAlternating.map_update_sub N i _ _
    rw [det_vandermonde_update_sub_one, ← Matrix.det_updateRow_smul, hrow, hsplit,
      Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Matrix.sum_det_updateRow_mul_row, hdet]
  ring

/-- The Vandermonde determinant of the first `m` values of a sequence, as a product of the
differences over the ordered pairs of `Finset.range m`.  The sign is left as an unevaluated power
of `-1`: the lowering identity multiplies it into both of its sides, where it cancels. -/
private theorem det_vandermonde_eq_prod_range {R : Type*} [CommRing R] (m : ℕ) (b : ℕ → R) :
    (Matrix.vandermonde fun i : Fin m => b i).det
      = (-1) ^ (∑ i : Fin m, (Finset.Ioi i).card)
        * ∏ k ∈ Finset.range m, ∏ l ∈ Finset.Ico (k + 1) m, (b k - b l) := by
  classical
  have hIoi : ∀ i : Fin m, ∏ j ∈ Finset.Ioi i, (b j - b i)
      = (-1) ^ (Finset.Ioi i).card * ∏ l ∈ Finset.Ico ((i : ℕ) + 1) m, (b i - b l) := by
    intro i
    have hprod := Finset.prod_map (Finset.Ioi i) Fin.valEmbedding (fun l => b i - b l)
    rw [Fin.map_valEmbedding_Ioi, ← Finset.Ico_add_one_left_eq_Ioo] at hprod
    rw [hprod, ← Finset.prod_neg]
    exact Finset.prod_congr rfl fun j _ => by simp
  rw [Matrix.det_vandermonde, Finset.prod_congr rfl fun i _ => hIoi i, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,
    Fin.prod_univ_eq_prod_range (fun k : ℕ => ∏ l ∈ Finset.Ico (k + 1) m, (b k - b l)) m]

/-- **The lowering identity, unwound.**  For a sequence in a commutative ring, the product of the
differences over the ordered pairs below a bound, with one term of the sequence lowered by one and
the result weighted by that term, summed over the terms below the bound, is the total of the terms
below the bound less `0 + 1 + ⋯ + (m - 1)`, times the product of the differences of the original
sequence. -/
theorem sum_mul_prod_sub_update_sub_one {R : Type*} [CommRing R] [IsDomain R] (m : ℕ) (b : ℕ → R) :
    (∑ i ∈ Finset.range m, b i *
        ∏ k ∈ Finset.range m, ∏ l ∈ Finset.Ico (k + 1) m,
          (Function.update b i (b i - 1) k - Function.update b i (b i - 1) l))
      = ((∑ i ∈ Finset.range m, b i) - ∑ i ∈ Finset.range m, (i : R))
        * ∏ k ∈ Finset.range m, ∏ l ∈ Finset.Ico (k + 1) m, (b k - b l) := by
  classical
  have hupd : ∀ i : Fin m, Function.update (fun k : Fin m => b k) i (b (i : ℕ) - 1)
      = fun k : Fin m => Function.update b (i : ℕ) (b (i : ℕ) - 1) (k : ℕ) := by
    intro i
    funext k
    rcases eq_or_ne k i with rfl | h
    · simp
    · rw [Function.update_of_ne h, Function.update_of_ne fun hc => h (Fin.val_injective hc)]
  have hterm : ∀ i : Fin m,
      (Matrix.vandermonde (Function.update (fun k : Fin m => b k) i (b (i : ℕ) - 1))).det
        = (-1) ^ (∑ i : Fin m, (Finset.Ioi i).card)
          * ∏ k ∈ Finset.range m, ∏ l ∈ Finset.Ico (k + 1) m,
              (Function.update b (i : ℕ) (b (i : ℕ) - 1) k
                - Function.update b (i : ℕ) (b (i : ℕ) - 1) l) := by
    intro i
    rw [hupd i, det_vandermonde_eq_prod_range m (Function.update b (i : ℕ) (b (i : ℕ) - 1))]
  have key := sum_mul_det_vandermonde_update_sub_one fun i : Fin m => b i
  rw [Finset.sum_congr rfl fun i _ => by rw [hterm i], det_vandermonde_eq_prod_range m b] at key
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => b i * ∏ k ∈ Finset.range m,
      ∏ l ∈ Finset.Ico (k + 1) m,
        (Function.update b i (b i - 1) k - Function.update b i (b i - 1) l)) m,
    ← Fin.sum_univ_eq_sum_range b m,
    ← Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : R)) m]
  -- A power of `-1` is a unit even when the coefficient ring has zero divisors.
  apply ((isUnit_neg_one (α := R)).pow (∑ i : Fin m, (Finset.Ioi i).card)).mul_right_inj.mp
  simpa only [Finset.mul_sum, mul_left_comm] using key

end TauCeti
