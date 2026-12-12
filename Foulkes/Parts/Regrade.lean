import Foulkes.FixedScale.Parts

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite Foulkes.TailStability

noncomputable section

variable {t : ℕ}

/-- The first exponent records the total degree, and the other exponents are unchanged. -/
def radialExponent (t : ℕ) : (Fin (t + 1) →₀ ℕ) →+ (Fin (t + 1) →₀ ℕ) where
  toFun m := stripExponent (Fin.cons m.degree (fun i => m i.succ))
  map_zero' := by
    ext j
    cases j using Fin.cases <;> simp
  map_add' m n := by
    ext j
    cases j using Fin.cases <;> simp

@[simp] theorem radialExponent_zero (m : Fin (t + 1) →₀ ℕ) : radialExponent t m 0 = m.degree := rfl

@[simp] theorem radialExponent_succ (m : Fin (t + 1) →₀ ℕ) (i : Fin t) :
    radialExponent t m i.succ = m i.succ := rfl

theorem radialExponent_injective (t : ℕ) : Function.Injective (radialExponent t) := by
  intro m n h
  have htail (i : Fin t) : m i.succ = n i.succ := by
    simpa only [radialExponent_succ] using congrFun (congrArg DFunLike.coe h) i.succ
  have hsum : (∑ j, m j) = ∑ j, n j := by
    simpa only [radialExponent_zero, Finsupp.degree_eq_sum] using congrFun (congrArg DFunLike.coe h) 0
  ext j
  exact congrFun (eq_of_tail_eq_of_sum_eq htail hsum) j

/-- Replace every tail variable `X i.succ` by `X 0 * X i.succ`. -/
def radialRegrade (t : ℕ) : P (t + 1) →ₐ[ℤ] P (t + 1) :=
  aeval (fun i => monomial (radialExponent t (Finsupp.single i 1)) 1)

theorem radialRegrade_monomial (m : Fin (t + 1) →₀ ℕ) (c : ℤ) :
    radialRegrade t (monomial m c) = monomial (radialExponent t m) c := by
  rw [radialRegrade, aeval_monomial]
  simp only [Finsupp.prod, monomial_pow, one_pow, ← monomial_sum_one,
    algebraMap_eq, C_mul_monomial, mul_one]
  have hs : (∑ i ∈ m.support, m i • Finsupp.single i 1) = m := by
    conv_rhs => rw [← m.sum_single]
    simp [Finsupp.sum, Finsupp.smul_single]
  have h := congrArg (radialExponent t) hs
  simp only [map_sum, map_nsmul] at h
  rw [h]

@[simp] theorem radialRegrade_X_zero (t : ℕ) : radialRegrade t (X 0) = X 0 := by
  rw [radialRegrade, aeval_X]
  change monomial (radialExponent t (Finsupp.single 0 1)) 1 = monomial (Finsupp.single 0 1) 1
  congr 2
  ext j
  cases j using Fin.cases <;> simp

@[simp] theorem radialRegrade_X_succ (i : Fin t) : radialRegrade t (X i.succ) = X 0 * X i.succ := by
  rw [radialRegrade, aeval_X]
  change monomial (radialExponent t (Finsupp.single i.succ 1)) 1 =
    monomial (Finsupp.single 0 1) 1 * monomial (Finsupp.single i.succ 1) 1
  rw [monomial_mul_monomial, mul_one]
  congr 2
  ext j
  cases j using Fin.cases <;> simp

theorem coeff_radialRegrade (f : P (t + 1)) (m : Fin (t + 1) →₀ ℕ) :
    (radialRegrade t f).coeff (radialExponent t m) = f.coeff m := by
  classical
  conv_lhs => rw [f.as_sum]
  simp only [map_sum, coeff_sum, radialRegrade_monomial, coeff_monomial,
    (radialExponent_injective t).eq_iff]
  simp [eq_comm]

private theorem radialExponent_eq_tail (m : Fin (t + 1) →₀ ℕ) :
    radialExponent t m = Finsupp.single 0 m.degree +
      Finsupp.mapDomain Fin.succ (stripExponent (fun i : Fin t => m i.succ)) := by
  ext j
  cases j using Fin.cases with
  | zero =>
    rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
    simp
  | succ i => rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Fin.succ_injective t)]; simp

/-- A homogeneous polynomial regrades as a single power of the radial variable
times its first-letter specialization. -/
theorem radialRegrade_homogeneous {f : P (t + 1)} {d : ℕ} (hf : f.IsHomogeneous d) :
    radialRegrade t f = X 0 ^ d * rename Fin.succ (firstOne t f) := by
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum]
  simp only [map_sum, mul_sum]
  apply sum_congr rfl
  intro m hm
  have hd := hf (mem_support_iff.1 hm)
  change m.weight (fun _ => (1 : ℕ)) = d at hd
  rw [← Finsupp.degree_eq_weight_one] at hd
  rw [radialRegrade_monomial, radialExponent_eq_tail, hd]
  have he : stripExponent (fun i => m i) = m := by ext i; simp
  have he' := firstOne_monomial (fun i => m i) (f.coeff m)
  rw [he] at he'
  rw [he', rename_monomial]
  change _ = (monomial (Finsupp.single 0 1) 1) ^ d * _
  simp [monomial_pow, monomial_mul_monomial, Finsupp.smul_single]

abbrev NonemptyAlphabet (t a : ℕ) := Σ k : Fin a, InnerWeights (t + 1) (k.val + 1)

/-- Shift the radial degree of a nonempty part down by one. -/
def shiftedLetter {a : ℕ} (β : NonemptyAlphabet t a) : P (t + 1) :=
  monomial (stripExponent (Fin.cons β.1.val (fun i : Fin t => β.2.val i.succ))) 1

theorem nonemptyParts_eq_completeSeries (t a : ℕ) :
    nonemptyParts (t + 1) a = completeSeries
      (fun β : NonemptyAlphabet t a => innerWeight (t + 1) (β.1.val + 1) β.2) := by
  unfold nonemptyParts completeSeries
  rw [Fintype.prod_sigma, ← Fin.prod_univ_eq_prod_range (fun j => shell (t + 1) (j + 1)) a]
  rfl

private theorem radialRegrade_innerWeight {a : ℕ} (β : NonemptyAlphabet t a) :
    radialRegrade t (innerWeight (t + 1) (β.1.val + 1) β.2) = X 0 * shiftedLetter β := by
  unfold innerWeight shiftedLetter
  rw [radialRegrade_monomial]
  change monomial _ (1 : ℤ) = monomial (Finsupp.single 0 1) 1 * monomial _ 1
  rw [monomial_mul_monomial, mul_one]
  congr 2
  ext i
  cases i using Fin.cases with
  | zero =>
    simp only [radialExponent_zero, Finsupp.degree_eq_sum, stripExponent_apply,
      Finsupp.add_apply, Finsupp.single_eq_same, Fin.cons_zero]
    rw [(mem_piAntidiag.1 β.2.property).1, Nat.add_comm]
  | succ i => simp

theorem radialRegrade_nonemptyParts (t a n : ℕ) :
    radialRegrade t (PowerSeries.coeff n (nonemptyParts (t + 1) a)) =
      X 0 ^ n * completeWeight (shiftedLetter (t := t) (a := a)) n := by
  rw [nonemptyParts_eq_completeSeries]
  change (radialRegrade t).toRingHom (completeWeight _ n) = _
  rw [completeWeight_map]
  change completeWeight (fun β : NonemptyAlphabet t a =>
      radialRegrade t (innerWeight (t + 1) (β.1.val + 1) β.2)) n = _
  simp_rw [radialRegrade_innerWeight]
  exact completeWeight_scale _ _ _

end
end Foulkes.FixedScale.Parts
