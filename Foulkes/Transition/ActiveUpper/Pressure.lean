import Foulkes.Transition.ActiveUpper.Coefficients
import Foulkes.Transition.ActiveGapReal.Pressure
import Foulkes.Transition.CountPressure

namespace Foulkes.FixedScale.Transition.ActiveUpper

open Finset Real Foulkes.Finite Foulkes.TailStability MvPolynomial Parts Spatial
open scoped Classical

noncomputable section

/-- A fixed-count coefficient permits a truncated geometric sum for each
letter. Small families of letters can therefore be bounded even at a pole. -/
theorem completeWeight_mul_pow_le_truncated_prod {ι : Type*} [Fintype ι] {y : ι → ℝ} {z : ℝ}
    (hy : ∀ i, 0 ≤ y i) (hz : 0 ≤ z) (n : ℕ) :
    z^n*completeWeight y n ≤ ∏ i, ∑ h ∈ range (n+1), (z*y i)^h := by
  rw [completeWeight_eq_sum_piAntidiag,mul_sum,prod_univ_sum]
  have hs : piAntidiag (univ : Finset ι) n ⊆ Fintype.piFinset (fun _ : ι ↦ range (n+1)) := by
    intro k hk
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_range.mpr
    rw [Nat.lt_succ_iff,← (mem_piAntidiag.mp hk).1]
    exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun f _ _ ↦
    prod_nonneg (fun i _ ↦ pow_nonneg (mul_nonneg hz (hy i)) _)))
  apply le_of_eq
  apply sum_congr rfl
  intro f hf
  rw [← (mem_piAntidiag.mp hf).1,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  simp_rw [mul_pow]

private theorem geomSum_le {y : ℝ} (hy : 0 ≤ y) (h₁ : y < 1) (n : ℕ) :
    ∑ h ∈ range (n+1), y^h ≤ (1-y)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hy h₁]
  exact (summable_geometric_of_lt_one hy h₁).sum_le_tsum _ fun _ _ ↦ pow_nonneg hy _

private theorem geomSum_le_card {y : ℝ} (hy : 0 ≤ y) (h₁ : y ≤ 1) (n : ℕ) :
    (∑ h ∈ range (n+1), y^h) ≤ (n:ℝ)+1 := by
  calc
    _ ≤ ∑ _ ∈ range (n+1), (1:ℝ) := sum_le_sum fun h _ ↦ pow_le_one₀ hy h₁
    _ = _ := by simp

private theorem low_card_le (k d : ℕ) : ((univ : Finset (Atom k d)).filter (fun a ↦ ¬2 ≤ ∑ i,part a i)).card ≤ k+1 := by
  let S := (univ : Finset (Atom k d)).filter (fun a ↦ ¬2 ≤ ∑ i,part a i)
  have hex (a : S) : (∀ i, part a.val i = 0) ∨ ∃ i, part a.val = fun j ↦ if j=i then 1 else 0 := by
    have h₀ : ∑ i, part a.val i < 2 := lt_of_not_ge (mem_filter.mp a.property).2
    by_cases h : ∀ i, part a.val i = 0
    · exact Or.inl h
    · push Not at h
      obtain ⟨i,hi⟩ := h
      have hb := single_le_sum (s:=univ) (f:=part a.val) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
      have h₁ : part a.val i = 1 := by omega
      refine Or.inr ⟨i,?_⟩
      funext j
      by_cases he : j=i
      · simpa [he] using h₁
      · rw [ite_eq_right he]
        have hm := sum_erase_add (s:=univ) (part a.val) (mem_univ i)
        have hu := single_le_sum (s:=univ.erase i) (f:=part a.val) (fun _ _ ↦ Nat.zero_le _)
          (mem_erase.mpr ⟨he,mem_univ _⟩)
        omega
  let g (a : S) : Option (Fin k) := if h : ∀ i, part a.val i = 0 then none else
    some ((hex a).resolve_left h).choose
  have hg (a : S) (j : Fin k) : part a.val j = (g a).elim 0 (fun i ↦ if j=i then 1 else 0) := by
    unfold g
    split_ifs with h
    · simpa only [Option.elim_none] using h j
    · exact congrFun (((hex a).resolve_left h).choose_spec) j
  have hi : Function.Injective g := by
    intro a b h
    apply Subtype.ext
    apply part_injective
    funext j
    rw [hg,hg,h]
  simpa only [Fintype.card_coe,Fintype.card_option,Fintype.card_fin] using Fintype.card_le_of_injective g hi

private theorem firstRow_eval_eq_atom {r d n : ℕ} (v : Fin (r+2) → ℝ) :
    (firstRowPlethysm (r+2) d n).eval₂ (Int.castRingHom ℝ) (fun i ↦ exp (v i)) =
      completeWeight (fun a : Atom (r+2) d ↦ exp (logAt a 0 v)) n := by
  rw [firstRowPlethysm_eval,← completeWeight_equiv (boundedTailEquiv r d)]
  congr 1
  funext a
  simp only [innerRealWeight,logAt,zero_add,exp_sum,exp_nat_mul]
  rfl

/-- The full specialization is bounded by the nonsingleton pressure.
The omitted empty and single-letter factors pay only a polynomial in the
prescribed outer count, including at count radius one. -/
theorem firstRow_eval_mul_le_nonsingletons {r : ℕ} (n d : ℕ) {u : ℝ} {v : Fin (r+2) → ℝ}
    (hu : u ≤ 0) (hv : ∀ i, v i < 0) :
    exp (u*n) * (firstRowPlethysm (r+2) d n).eval₂ (Int.castRingHom ℝ) (fun i ↦ exp (v i)) ≤
      ((n:ℝ)+1)^(r+3)*exp (pressure (parts (r+2) d 2) u v) := by
  let S := parts (r+2) d 2
  let T := (univ : Finset (Atom (r+2) d)).filter (fun a ↦ ¬2 ≤ ∑ i, part a i)
  let E (a : Atom (r+2) d) := ∑ h ∈ range (n+1), (exp (logAt a u v))^h
  rw [firstRow_eval_eq_atom, mul_comm u, exp_nat_mul]
  have hu' (a : Atom (r+2) d) : exp u*exp (logAt a 0 v) = exp (logAt a u v) := by
    rw [← exp_add]
    simp [logAt]
  refine (completeWeight_mul_pow_le_truncated_prod (fun _ ↦ (exp_pos _).le) (exp_pos u).le n).trans ?_
  simp_rw [hu']
  change ∏ a, E a ≤ _
  have hprod : (∏ a ∈ T, E a)*(∏ a ∈ S, E a) = ∏ a, E a :=
    (mul_comm _ _).trans (prod_filter_mul_prod_filter_not univ (fun a ↦ 2 ≤ ∑ i, part a i) E)
  rw [← hprod]
  have hT : (∏ a ∈ T, E a) ≤ ((n:ℝ)+1)^(r+3) := by
    have hE (a : Atom (r+2) d) : 0 ≤ E a := sum_nonneg fun _ _ ↦ by positivity
    refine (prod_le_prod₀ (fun a _ ↦ hE a) (g:=fun _ ↦ (n:ℝ)+1) (fun a _ ↦ ?_)).trans ?_
    · exact geomSum_le_card (exp_pos _).le (exp_le_one_iff.mpr (add_nonpos hu
        (sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hv i).le))) n
    · rw [prod_const]
      exact pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) n]) (low_card_le (r+2) d)
  have hS : (∏ a ∈ S, E a) ≤ exp (pressure S u v) := by
    unfold pressure
    rw [exp_sum]
    refine prod_le_prod₀ (fun a _ ↦ sum_nonneg fun _ _ ↦ by positivity) fun a ha ↦ ?_
    have hp := exp_lt_one_iff.mpr (logAt_neg hu hv (nonsingleton _ _ a ha))
    unfold binaryPotential
    rw [exp_neg,exp_log (sub_pos.mpr hp)]
    exact geomSum_le (exp_pos _).le hp n
  exact mul_le_mul hT hS (prod_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) (by positivity)

end
end Foulkes.FixedScale.Transition.ActiveUpper
