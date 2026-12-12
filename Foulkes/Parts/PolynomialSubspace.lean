import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.CharZero.Infinite

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial

noncomputable section

variable {σ V : Type*} [AddCommGroup V] [Module ℂ V]

/-- If all scalar evaluations of a finite vector polynomial lie in a subspace,
its coefficient vectors lie there as well. -/
theorem coefficient_mem_of_evaluations_mem (U : Submodule ℂ V) (s : Finset (σ →₀ ℕ))
    (c : (σ →₀ ℕ) → V) (h : ∀ z : σ → ℂ, (∑ d ∈ s, (d.prod fun i n => z i ^ n) • c d) ∈ U)
    {e : σ →₀ ℕ} (he : e ∈ s) : c e ∈ U := by
  by_contra hn
  obtain ⟨F,hF,hU⟩ := U.exists_dual_map_eq_bot_of_notMem hn inferInstance
  let P : MvPolynomial σ ℂ := ∑ d ∈ s, monomial d (F (c d))
  have hP : P = 0 := by
    apply MvPolynomial.funext
    intro z
    have hz : F (∑ d ∈ s, (d.prod fun i n => z i ^ n) • c d) ∈ U.map F := ⟨_,h z,rfl⟩
    rw [hU,Submodule.mem_bot,map_sum] at hz
    unfold P
    simp only [map_sum,eval_monomial,map_smul,smul_eq_mul,mul_comm] at hz ⊢
    exact hz
  apply hF
  have h0 := congrArg (fun p : MvPolynomial σ ℂ => p.coeff e) hP
  unfold P at h0
  rw [coeff_sum,sum_eq_single_of_mem e he] at h0
  · simpa using h0
  · intro d _ hd
    simp [coeff_monomial,hd]

end
end Foulkes.FixedScale.Parts
