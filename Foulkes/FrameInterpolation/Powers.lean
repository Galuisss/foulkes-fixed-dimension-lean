module

public import Foulkes.FrameInterpolation.RowReadout
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public noncomputable section

open scoped BigOperators
open Finset MvPolynomial

namespace Foulkes.FrameInterpolation

variable {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {K : Type*} [Field K]
variable {n p : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
private theorem boxPolynomial_of_homogeneous {P : MvPolynomial σ K} (hP : P.IsHomogeneous n) :
    boxPolynomial (boxCoefficients (fun _ => n) n P) = P := by
  ext d
  by_cases hdeg : d.degree = n
  · apply coeff_boxPolynomial_boxCoefficients hP
    intro i
    change d i ≤ n
    rw [← hdeg, Finsupp.degree_eq_sum]
    exact single_le_sum (f := fun i => d i) (fun k _ => Nat.zero_le (d k)) (mem_univ i)
  · rw [(boxPolynomial_isHomogeneous _).coeff_eq_zero hdeg, hP.coeff_eq_zero hdeg]

omit [DecidableEq σ] in
private theorem multinomial_ne_zero_of_degree {d : σ →₀ ℕ} (hd : d.degree < p) :
    (d.multinomial : K) ≠ 0 := by
  intro h
  have hs := Nat.multinomial_spec univ d
  rw [Finsupp.multinomial_of_support_subset (subset_univ _), ← Finsupp.degree_eq_sum] at hs
  have hK := congrArg (fun n : ℕ => (n : K)) hs
  push_cast at hK
  rw [h, mul_zero] at hK
  exact factorial_ne_zero_of_lt_char hd hK.symm

/-- Over an infinite field of characteristic greater than the degree, powers of linear
forms span the homogeneous component. -/
theorem span_linearPowers_eq_homogeneousSubmodule [Infinite K] (hn : n < p) :
    Submodule.span K (Set.range fun x : σ → K =>
      ((∑ i, x i • X i : MvPolynomial σ K) ^ n)) = homogeneousSubmodule σ K n := by
  let S := Submodule.span K (Set.range fun x : σ → K =>
    ((∑ i, x i • X i : MvPolynomial σ K) ^ n))
  have hhom (x : σ → K) : ((∑ i, x i • X i : MvPolynomial σ K) ^ n).IsHomogeneous n := by
    have h : (∑ i, x i • X i : MvPolynomial σ K).IsHomogeneous 1 := by
      apply IsHomogeneous.sum
      intro i _
      exact Submodule.smul_mem (homogeneousSubmodule σ K 1) _ (isHomogeneous_X K i)
    simpa only [one_mul] using h.pow n
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro _ ⟨x, rfl⟩
    exact hhom x
  · apply (Subspace.dualAnnihilator_le_dualAnnihilator_iff
      (W := S) (W' := homogeneousSubmodule σ K n)).1
    intro φ hφ
    apply (Submodule.mem_dualAnnihilator φ).2
    intro P hP
    let T := boxPolynomial (fun α : DegreeIndex σ n =>
      ((boxExponent α).multinomial : K) * φ (monomial (boxExponent α) 1))
    have hmono (d : σ →₀ ℕ) (a : K) :
        φ (monomial d a) = a * φ (monomial d 1) := by
      have h : monomial d a = a • monomial d 1 := by rw [smul_monomial, smul_eq_mul, mul_one]
      rw [h, map_smul, smul_eq_mul]
    have hpow (x : σ → K) (α : DegreeIndex σ n) :
        (((∑ i, x i • X i : MvPolynomial σ K) ^ n)).coeff (boxExponent α) =
          ((boxExponent α).multinomial : K) * (boxExponent α).prod (fun r k => x r ^ k) := by
      rw [coeff_linearCombination_X_pow_of_fintype, ite_eq_left]
      exact degree_boxExponent α
    have hT : T = 0 := by
      apply MvPolynomial.funext
      intro x
      let G := ((∑ i, x i • X i : MvPolynomial σ K) ^ n)
      have hx : G ∈ S := Submodule.subset_span ⟨x, rfl⟩
      have hG : φ G = 0 := ((Submodule.mem_dualAnnihilator φ).1 hφ) G hx
      rw [map_zero, ← hG]
      have hGG : boxPolynomial (boxCoefficients (fun _ => n) n G) = G :=
        boxPolynomial_of_homogeneous (hhom x)
      rw [← hGG]
      simp only [T, boxPolynomial, map_sum, eval_monomial, boxCoefficients]
      apply sum_congr rfl
      intro α _
      rw [hmono (boxExponent α) (G.coeff (boxExponent α))]
      change _ = (((∑ i, x i • X i : MvPolynomial σ K) ^ n).coeff (boxExponent α)) * _
      rw [hpow]
      ac_rfl
    have hφmono (α : DegreeIndex σ n) : φ (monomial (boxExponent α) 1) = 0 := by
      have h := congrArg (fun Q : MvPolynomial σ K => Q.coeff (boxExponent α)) hT
      simp only [T, coeff_boxPolynomial, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
      exact (mul_eq_zero.1 h).resolve_left
        (multinomial_ne_zero_of_degree (by rwa [degree_boxExponent]))
    rw [← boxPolynomial_of_homogeneous hP]
    simp only [boxPolynomial, map_sum]
    apply sum_eq_zero
    intro α _
    rw [hmono, hφmono, mul_zero]

end Foulkes.FrameInterpolation
