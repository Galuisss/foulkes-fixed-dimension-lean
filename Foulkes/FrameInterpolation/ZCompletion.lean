module

public import Foulkes.FrameInterpolation.Powers
public import Mathlib.LinearAlgebra.PiTensorProduct.Generators

@[expose] public noncomputable section

open scoped BigOperators
open Finset MvPolynomial

namespace Foulkes.FrameInterpolation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {m : ι → ℕ} {k C : ℕ}

/-- Allocate the required degree to each factor within the coordinate bounds. -/
theorem exists_bounded_degree_allocation (h : k * C ≤ ∑ i, m i) :
    ∃ d : Fin k → ι →₀ ℕ, (∀ j, (d j).degree = C) ∧ (∑ j, d j) ≤ exponent m := by
  induction k generalizing m with
  | zero =>
    exact ⟨Fin.elim0, fun j => Fin.elim0 j, by simp only [Fin.sum_univ_zero, zero_le]⟩
  | succ k ih =>
    have hC : C ≤ ∑ i, m i := by rw [Nat.succ_mul] at h; omega
    let α : BoxDegree m 0 := ⟨fun _ => 0, by simp⟩
    obtain ⟨β, _⟩ := exists_boxExtension α (Nat.zero_le C) hC
    let m' : ι → ℕ := fun i => m i - boxExponent β i
    have hβ (i : ι) : boxExponent β i ≤ m i := Nat.le_of_lt_succ (β.val i).is_lt
    have hsum : (∑ i, m' i) = (∑ i, m i) - C := by
      change (∑ i, (m i - boxExponent β i)) = _
      rw [Finset.sum_tsub_distrib _ (fun i _ => hβ i), ← Finsupp.degree_eq_sum, degree_boxExponent]
    obtain ⟨d, hd, hbound⟩ := ih (m := m') (by rw [hsum]; rw [Nat.succ_mul] at h; omega)
    refine ⟨Fin.cons (boxExponent β) d, ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact degree_boxExponent β
      | succ j => exact hd j
    · rw [Fin.sum_univ_succ]
      intro i
      have hi := hbound i
      simp only [exponent_apply, m'] at hi
      simp only [Fin.cons_zero, Fin.cons_succ, Finsupp.add_apply, exponent_apply]
      have hβi := hβ i
      omega

variable {K : Type*} [Field K] [Infinite K]
variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- The remaining (z)-variables can be completed to a nonzero top coefficient using
`k` powers of degree `C` and a monomial for the remaining linear factors. -/
theorem exists_nonzero_completion (hC : C < p) (h : k * C ≤ ∑ i, m i) :
    ∃ r : ι →₀ ℕ, r.degree = (∑ i, m i) - k * C ∧
      ∃ b : Fin k → ι → K,
        (monomial r 1 * ∏ j, ((∑ i, b j i • X i) ^ C : MvPolynomial ι K)).coeff
          (exponent m) ≠ 0 := by
  classical
  obtain ⟨d, hd, hbound⟩ := exists_bounded_degree_allocation h
  let r := exponent m - ∑ j, d j
  have hr : r + ∑ j, d j = exponent m := tsub_add_cancel_of_le hbound
  have hrdeg : r.degree = (∑ i, m i) - k * C := by
    have hdeg := congrArg Finsupp.degree hr
    simp only [map_add, map_sum, hd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_id, Finsupp.degree_eq_sum (exponent m), exponent_apply] at hdeg
    omega
  let H := homogeneousSubmodule ι K C
  let A (b : ι → K) : H :=
    ⟨(∑ i, b i • X i) ^ C, by
      have hh : (∑ i, b i • X i : MvPolynomial ι K).IsHomogeneous 1 :=
        IsHomogeneous.sum _ _ _ fun i _ =>
          Submodule.smul_mem (homogeneousSubmodule ι K 1) _ (isHomogeneous_X K i)
      change ((∑ i, b i • X i : MvPolynomial ι K) ^ C).IsHomogeneous C
      simpa only [one_mul] using hh.pow C⟩
  have hspan : Submodule.span K (Set.range A) = ⊤ := by
    apply Submodule.map_injective_of_injective (f := H.subtype) Subtype.val_injective
    rw [Submodule.map_span, ← Set.range_comp', Submodule.map_top, H.range_subtype]
    exact span_linearPowers_eq_homogeneousSubmodule hC
  let L : MvPolynomial ι K →ₗ[K] K := {
    toFun := fun P => (monomial r 1 * P).coeff (exponent m)
    map_add' := by intro F G; simp [mul_add]
    map_smul' := by intro s F; simp }
  let M := L.compMultilinearMap
    ((MultilinearMap.mkPiAlgebra K (Fin k) (MvPolynomial ι K)).compLinearMap fun _ => H.subtype)
  refine ⟨r, hrdeg, ?_⟩
  by_contra! hz
  have hzero : M = 0 := by
    apply MultilinearMap.ext_of_span_eq_top (g := fun {_ : Fin k} => A) (fun _ => hspan)
    intro b
    exact hz b
  let test (j : Fin k) : H := ⟨monomial (d j) 1, isHomogeneous_monomial _ (hd j)⟩
  have hval := congrArg (fun f : MultilinearMap K (fun _ : Fin k => H) K => f test) hzero
  simp only [zero_apply, M, LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    Submodule.subtype_apply] at hval
  change (monomial r (1 : K) * ∏ j, monomial (d j) 1).coeff (exponent m) = 0 at hval
  rw [← monomial_sum_one, monomial_mul_monomial, hr, one_mul,
    coeff_monomial, ite_eq_left rfl] at hval
  exact one_ne_zero hval

end Foulkes.FrameInterpolation
