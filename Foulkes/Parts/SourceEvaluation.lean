import Foulkes.Parts.ShortSource
import Foulkes.FixedScale.Uncapped.Majorant
import Mathlib.Algebra.Order.Rearrangement

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite Foulkes.TailStability
open Foulkes.FixedScale.Uncapped

namespace Foulkes.FixedScale.Parts

noncomputable section

private theorem completeWeight_one_real {A : Type*} [Fintype A] (w : A → ℝ) :
    completeWeight w 1 = ∑ a, w a := by
  simpa [powerWeight] using completeWeight_newton w 0

/-- Marking one occurrence in a multiset gives the one-step complete weight bound. -/
theorem completeWeight_succ_le_one_mul {A : Type*} [Fintype A] (w : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (n : ℕ) :
    completeWeight w (n+1) ≤ (∑ a, w a) * completeWeight w n := by
  let S (k : ℕ) := piAntidiag (univ : Finset A) k
  let W (α : A → ℕ) := ∏ a, w a ^ α a
  have hS {k} {α : A → ℕ} : α ∈ S k ↔ ∑ a, α a = k := by
    simp [S, mem_piAntidiag]
  have positive (γ : S (n+1)) : ∃ a, 0 < γ.val a := by
    by_contra! h
    have hz : ∑ a, γ.val a = 0 := sum_eq_zero (fun a _ ↦ Nat.eq_zero_of_le_zero (h a))
    rw [hS.mp γ.property] at hz
    omega
  let mark (γ : S (n+1)) : A := (positive γ).choose
  have hmark (γ : S (n+1)) : 0 < γ.val (mark γ) := (positive γ).choose_spec
  let del (γ : S (n+1)) (a : A) := if a = mark γ then γ.val a - 1 else γ.val a
  have hdel (γ : S (n+1)) : del γ ∈ S n := by
    rw [hS]
    have he : (∑ a ∈ univ.erase (mark γ), γ.val a) + γ.val (mark γ) = n+1 := by
      rw [sum_erase_add _ _ (mem_univ _), hS.mp γ.property]
    rw [← sum_erase_add _ _ (mem_univ (mark γ))]
    have he' : ∑ a ∈ univ.erase (mark γ), del γ a = ∑ a ∈ univ.erase (mark γ), γ.val a := by
      exact sum_congr rfl (fun a ha ↦ ite_eq_right (mem_erase.mp ha).1)
    rw [he', show del γ (mark γ) = γ.val (mark γ)-1 by simp [del]]
    have := hmark γ
    omega
  let f (γ : S (n+1)) : A × S n := (mark γ, ⟨del γ, hdel γ⟩)
  have hf : Function.Injective f := by
    intro γ γ' he
    have hm : mark γ = mark γ' := congrArg Prod.fst he
    have hd : del γ = del γ' := congrArg (fun g : A × S n ↦ g.2.val) he
    apply Subtype.ext
    funext a
    have hh := congrFun hd a
    by_cases ha : a = mark γ
    · have hp := hmark γ
      have hp' := hmark γ'
      subst a
      simp only [del, ite_eq_left rfl, ite_eq_left hm] at hh
      rw [← hm] at hp'
      omega
    · simpa [del, ← hm, ha] using hh
  have hwf (γ : S (n+1)) : W γ.val = w (f γ).1 * W (f γ).2.val := by
    change W γ.val = w (mark γ) * W (del γ)
    unfold W
    rw [← prod_erase_mul _ _ (mem_univ (mark γ)),
      ← prod_erase_mul _ _ (mem_univ (mark γ))]
    have he : ∏ a ∈ univ.erase (mark γ), w a ^ del γ a =
        ∏ a ∈ univ.erase (mark γ), w a ^ γ.val a :=
      prod_congr rfl (fun a ha ↦ by rw [show del γ a = γ.val a from ite_eq_right (mem_erase.mp ha).1])
    rw [he, show del γ (mark γ) = γ.val (mark γ)-1 by simp [del]]
    conv_lhs => rw [show γ.val (mark γ) = γ.val (mark γ)-1+1 by have := hmark γ; omega, pow_succ]
    ring
  rw [completeWeight_eq_sum_piAntidiag, completeWeight_eq_sum_piAntidiag]
  change ∑ γ ∈ S (n+1), W γ ≤ (∑ a, w a) * ∑ β ∈ S n, W β
  rw [← sum_coe_sort (S (n+1)) W, ← sum_coe_sort (S n) W, sum_mul]
  simp_rw [mul_sum]
  rw [← Fintype.sum_prod_type (fun g : A × S n ↦ w g.1 * W g.2.val)]
  exact sum_le_sum_of_injOn f hf.injOn (subset_univ _)
    (fun γ _ ↦ (hwf γ).le)
    (fun g _ _ ↦ mul_nonneg (hw g.1) (prod_nonneg (fun a _ ↦ pow_nonneg (hw a) _)))

/-- The ordinary complete symmetric polynomial evaluates as a sum over degree-(d) colours. -/
theorem hAdams_one_eval {n d : ℕ} (x : Fin n → ℝ) :
    (hAdams n 1 d).eval₂ (Int.castRingHom ℝ) x =
      ∑ α : InnerWeights n d, innerRealWeight x α := by
  rw [← plethysmWeight_one_outer, eval_plethysmWeight_eq_completeWeight, completeWeight_one_real]

theorem hAdams_one_eval_le {n d : ℕ} {x : Fin (n+1) → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hdesc : Antitone x) :
    (hAdams (n+1) 1 d).eval₂ (Int.castRingHom ℝ) x ≤
      ((d+1 : ℕ) : ℝ)^(n+1) * x 0^d := by
  have he (α : InnerWeights (n+1) d) := (mem_piAntidiag.mp α.property).1
  have hle (α : InnerWeights (n+1) d) (i : Fin (n+1)) : α.val i ≤ d :=
    (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans_eq (he α)
  let f (α : InnerWeights (n+1) d) (i : Fin (n+1)) : Fin (d+1) := ⟨α.val i, Nat.lt_succ_of_le (hle α i)⟩
  have hc : Fintype.card (InnerWeights (n+1) d) ≤ (d+1)^(n+1) := by
    simpa using Fintype.card_le_of_injective f
      (fun _ _ heq ↦ Subtype.ext (funext (fun i ↦ congrArg Fin.val (congrFun heq i))))
  rw [hAdams_one_eval]
  calc
    _ ≤ ∑ _ : InnerWeights (n+1) d, x 0^d := by
      refine sum_le_sum (fun α _ ↦ ?_)
      unfold innerRealWeight
      conv_rhs => rw [← he α, ← prod_pow_eq_pow_sum]
      exact prod_le_prod₀ (fun i _ ↦ pow_nonneg (hx i) _)
        (fun i _ ↦ pow_le_pow_left₀ (hx i) (hdesc (Fin.zero_le i)) _)
    _ ≤ _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg (hx 0) d)

theorem firstRowPlethysm_eval {n d k : ℕ} (x : Fin n → ℝ) :
    (firstRowPlethysm n d k).eval₂ (Int.castRingHom ℝ) x =
      completeWeight (fun α : FirstRowAlphabet n d ↦ innerRealWeight x α.2) k := by
  unfold firstRowPlethysm
  change MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x
    (completeWeight (fun α : FirstRowAlphabet n d ↦ innerWeight n α.1 α.2) k) = _
  rw [completeWeight_map]
  congr 1
  funext α
  change (innerWeight n α.1 α.2).eval₂ (Int.castRingHom ℝ) x = _
  rw [innerWeight, eval₂_monomial, map_one, one_mul, Finsupp.prod_pow]
  simp [innerRealWeight]

/-- Evaluation is bounded by the Euler product on the full alphabet, including its unit letter. -/
theorem firstRowPlethysm_eval_mul_pow_le_euler {n d k : ℕ} {x : Fin n → ℝ} {z : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hz : 0 ≤ z)
    (hsmall : ∀ α : FirstRowAlphabet n d, z * innerRealWeight x α.2 < 1) :
    (firstRowPlethysm n d k).eval₂ (Int.castRingHom ℝ) x * z^k ≤
      ∏ α : FirstRowAlphabet n d, (1 - z * innerRealWeight x α.2)⁻¹ := by
  rw [firstRowPlethysm_eval, mul_comm]
  exact completeWeight_mul_pow_le_prod hz
    (fun _ ↦ prod_nonneg fun i _ ↦ pow_nonneg (hx i) _) hsmall k

private theorem series_coeff_shell_mul (n j k : ℕ) :
    (∑ i ∈ range (k+1), plethysmWeight n (j+1) i * firstRowPlethysm n j (k-i)) =
      firstRowPlethysm n (j+1) k := by
  have he : series n (j+1) = shell n (j+1) * series n j := by
    rw [series, prod_range_succ, mul_comm]
    rfl
  rw [← series_coeff, he, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [series_coeff]
  rfl

/-- The raw source shell can be counted by marking one part of its new degree. -/
theorem rawShell_eval_le {n a j : ℕ} (ha : 0 < a) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) :
    (∑ i ∈ range a, plethysmWeight n (j+1) (i+1) * firstRowPlethysm n j (a-(i+1))).eval₂
        (Int.castRingHom ℝ) x ≤
      (hAdams n 1 (j+1)).eval₂ (Int.castRingHom ℝ) x *
        (firstRowPlethysm n (j+1) (a-1)).eval₂ (Int.castRingHom ℝ) x := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  rw [Nat.succ_sub_one, ← series_coeff_shell_mul]
  let ev := eval₂Hom (Int.castRingHom ℝ) x
  change ev _ ≤ ev _ * ev _
  simp only [map_sum, map_mul, Finset.mul_sum]
  refine sum_le_sum (fun i _ ↦ ?_)
  rw [← mul_assoc, show a+1-(i+1) = a-i by omega]
  have hfirst : 0 ≤ ev (firstRowPlethysm n j (a-i)) := by
    change 0 ≤ (firstRowPlethysm n j (a-i)).eval₂ (Int.castRingHom ℝ) x
    rw [firstRowPlethysm_eval, completeWeight_eq_sum_piAntidiag]
    exact sum_nonneg (fun _ _ ↦ prod_nonneg (fun _ _ ↦
      pow_nonneg (prod_nonneg (fun l _ ↦ pow_nonneg (hx l) _)) _))
  apply mul_le_mul_of_nonneg_right _ hfirst
  change (plethysmWeight n (j+1) (i+1)).eval₂ (Int.castRingHom ℝ) x ≤
    (hAdams n 1 (j+1)).eval₂ (Int.castRingHom ℝ) x *
      (plethysmWeight n (j+1) i).eval₂ (Int.castRingHom ℝ) x
  rw [hAdams_one_eval, eval_plethysmWeight_eq_completeWeight, eval_plethysmWeight_eq_completeWeight]
  exact completeWeight_succ_le_one_mul _ (fun _ ↦ prod_nonneg (fun l _ ↦ pow_nonneg (hx l) _)) i


private theorem nonnegative_completeWeight {σ A : Type*} [Fintype A] (w : A → MvPolynomial σ ℤ)
    (hw : ∀ a, AbsDominated (w a) (w a)) (k : ℕ) :
    AbsDominated (completeWeight w k) (completeWeight w k) := by
  rw [completeWeight_eq_sum_piAntidiag]
  apply AbsDominated.sum
  intro α _
  apply AbsDominated.prod
  intro a _
  induction α a with
  | zero => exact AbsDominated.self (fun e ↦ by rw [pow_zero, coeff_one]; split <;> norm_num)
  | succ m ih =>
    rw [pow_succ]
    exact ih.mul (hw a)

private theorem weightStaircase_prod_perm_le {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) (hdesc : Antitone x) (σ : Equiv.Perm (Fin n)) :
    (∏ i, x i ^ weightStaircase n (σ i)) ≤ ∏ i, x i ^ weightStaircase n i := by
  let f (i : Fin n) := Real.log (x i)
  let g (i : Fin n) : ℝ := weightStaircase n i
  have hf : Antitone f := fun _ j hij ↦ Real.log_le_log (hx j) (hdesc hij)
  have hg : Antitone g := fun _ _ hij ↦ by
    unfold g
    exact_mod_cast (weightStaircase_strictAnti n).antitone hij
  have hs := (hf.monovary hg).sum_mul_comp_perm_le_sum_mul (σ := σ)
  have he (τ : Equiv.Perm (Fin n)) :
      (∏ i, x i ^ weightStaircase n (τ i)) = Real.exp (∑ i, f i * g (τ i)) := by
    rw [Real.exp_sum]
    refine prod_congr rfl fun i _ ↦ ?_
    unfold f g
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (hx _)]
  have he₀ : (∏ i, x i ^ weightStaircase n i) = Real.exp (∑ i, f i * g i) := by
    simpa only [Equiv.refl_apply] using he (Equiv.refl _)
  rw [he, he₀]
  exact Real.exp_le_exp.mpr hs

set_option maxHeartbeats 800000 in
/-- The dense-shell upper bound after evaluation at positive descending arguments. -/
theorem sourceShells_eval_le {r : ℕ} (v : Configuration r) (j : ℕ)
    {x : Fin (r+2) → ℝ} (hx : ∀ i, 0 < x i) (hdesc : Antitone x) :
    sourceShells v j * (∏ i, x i ^ v.rows i.succ) ≤
      ((r+2).factorial : ℝ) * (∏ i, (1+x i)) *
        (hAdams (r+2) 1 (j+1)).eval₂ (Int.castRingHom ℝ) x *
        (firstRowPlethysm (r+2) (j+1) (v.a-1)).eval₂ (Int.castRingHom ℝ) x := by
  let n := r+2
  let raw : P n := ∑ i ∈ range v.a,
    plethysmWeight n (j+1) (i+1) * firstRowPlethysm n j (v.a-(i+1))
  let Δ : P n := ∑ σ : Equiv.Perm (Fin n),
    monomial (stripExponent (fun i ↦ weightStaircase n (σ i))) 1
  let V : P n := ∏ i : Fin n, (1+X i)
  let D : ℝ := ∏ i : Fin n, x i ^ weightStaircase n i
  let ev := eval₂Hom (Int.castRingHom ℝ) x
  have hletter (d : ℕ) (α : InnerWeights n d) :
      AbsDominated (innerWeight n d α) (innerWeight n d α) :=
    AbsDominated.monomial _ (by norm_num : |(1 : ℤ)| ≤ 1)
  have hraw : AbsDominated raw raw := by
    apply AbsDominated.sum
    intro i _
    unfold plethysmWeight firstRowPlethysm
    exact (nonnegative_completeWeight _ (hletter (j+1)) _).mul
      (nonnegative_completeWeight (fun α : FirstRowAlphabet n j ↦ innerWeight n α.1 α.2)
        (fun α ↦ hletter α.1 α.2) _)
  have hV : AbsDominated (∏ i : Fin n, (1-X i)) V := by
    apply AbsDominated.prod
    intro i _
    rw [sub_eq_add_neg]
    exact (AbsDominated.self (fun e ↦ by rw [coeff_one]; split <;> norm_num)).add
      ((AbsDominated.monomial (Finsupp.single i 1) (by norm_num : |(1 : ℤ)| ≤ 1)).neg)
  have hΔ : AbsDominated (stripAlternant (weightStaircase n)) Δ := by
    apply AbsDominated.sum
    intro σ _
    apply AbsDominated.monomial
    rcases Int.units_eq_one_or σ.sign with hs | hs <;> simp [hs]
  have h := ((hV.mul hraw).mul hΔ).coeff_mul_weight_le_eval
    (fun i ↦ (hx i).le) (stripExponent (fun i ↦ v.rows i.succ + weightStaircase n i))
  simp only [stripExponent_apply, pow_add, prod_mul_distrib] at h
  change |sourceShells v j| * ((∏ i, x i ^ v.rows i.succ)*D) ≤ ev (V*raw*Δ) at h
  have hD : 0 < D := prod_pos (fun i _ ↦ pow_pos (hx i) _)
  have hw : 0 ≤ ∏ i, x i ^ v.rows i.succ := prod_nonneg (fun i _ ↦ pow_nonneg (hx i).le _)
  have hVe : ev V = ∏ i, (1+x i) := by simp [V, ev, n]
  have hV₀ : 0 ≤ ev V := by rw [hVe]; exact prod_nonneg (fun i _ ↦ by linarith [hx i])
  have hΔall : ev Δ = ∑ σ : Equiv.Perm (Fin n), ∏ i, x i ^ weightStaircase n (σ i) := by
    unfold Δ
    rw [map_sum]
    refine sum_congr rfl (fun σ _ ↦ ?_)
    change MvPolynomial.eval₂ _ _ (monomial _ _) = _
    rw [eval₂_monomial, map_one, one_mul, Finsupp.prod_pow]
    simp only [stripExponent_apply]
  have hΔe : ev Δ ≤ (n.factorial : ℝ)*D := by
    rw [hΔall]
    exact (sum_le_sum (g := fun _ ↦ D)
      (fun σ _ ↦ weightStaircase_prod_perm_le hx hdesc σ)).trans_eq
      (by simp [Fintype.card_perm, nsmul_eq_mul, n])
  have hΔ₀ : 0 ≤ ev Δ := by
    rw [hΔall]
    exact sum_nonneg (fun σ _ ↦ prod_nonneg (fun i _ ↦ pow_nonneg (hx i).le _))
  have hH := rawShell_eval_le (n := n) (a := v.a) (j := j)
    (lt_of_lt_of_le (by decide : 0 < 2) v.a_ge_two) (fun i ↦ (hx i).le)
  have hraw₀ : 0 ≤ ev raw := by
    have h0 := hraw.coeff_mul_weight_le_eval (fun i ↦ (hx i).le) 0
    exact (mul_nonneg (abs_nonneg _) (prod_nonneg (fun i _ ↦ pow_nonneg (hx i).le _))).trans h0
  have hprod :
      0 ≤ (hAdams n 1 (j+1)).eval₂ (Int.castRingHom ℝ) x *
        (firstRowPlethysm n (j+1) (v.a-1)).eval₂ (Int.castRingHom ℝ) x := hraw₀.trans hH
  apply le_of_mul_le_mul_right _ hD
  calc
    (sourceShells v j * ∏ i, x i ^ v.rows i.succ) * D
      ≤ |sourceShells v j| * ((∏ i, x i ^ v.rows i.succ)*D) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hw hD.le)
    _ ≤ ev (V*raw*Δ) := h
    _ ≤ ev V * ((hAdams n 1 (j+1)).eval₂ (Int.castRingHom ℝ) x *
          (firstRowPlethysm n (j+1) (v.a-1)).eval₂ (Int.castRingHom ℝ) x) *
          ((n.factorial : ℝ)*D) := by
      simp only [map_mul]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hH hV₀) hΔe hΔ₀ (mul_nonneg hV₀ hprod)
    _ = _ := by rw [hVe]; ring

/-- A weighted bound by the complete Euler product on degrees up to the new shell. -/
theorem sourceShells_eval_mul_pow_le_euler {r : ℕ} (v : Configuration r) (j : ℕ)
    {x : Fin (r+2) → ℝ} (hx : ∀ i, 0 < x i) (hdesc : Antitone x) {z : ℝ} (hz : 0 ≤ z)
    (hsmall : ∀ α : FirstRowAlphabet (r+2) (j+1), z * innerRealWeight x α.2 < 1) :
    sourceShells v j * (∏ i, x i ^ v.rows i.succ) * z^(v.a-1) ≤
      ((r+2).factorial : ℝ) * (∏ i, (1+x i)) *
        ((((j+2 : ℕ) : ℝ)^(r+2)) * x 0^(j+1)) *
        ∏ α : FirstRowAlphabet (r+2) (j+1), (1 - z * innerRealWeight x α.2)⁻¹ := by
  have h := mul_le_mul_of_nonneg_right (sourceShells_eval_le v j hx hdesc) (pow_nonneg hz (v.a-1))
  refine h.trans ?_
  rw [mul_assoc]
  have hH₀ : 0 ≤ (hAdams (r+2) 1 (j+1)).eval₂ (Int.castRingHom ℝ) x := by
    rw [hAdams_one_eval]
    exact sum_nonneg (fun _ _ ↦ prod_nonneg (fun i _ ↦ pow_nonneg (hx i).le _))
  have hP₀ : 0 ≤ ∏ i : Fin (r+2), (1+x i) :=
    prod_nonneg (fun i _ ↦ by linarith [hx i])
  have hE₀ : 0 ≤ (firstRowPlethysm (r+2) (j+1) (v.a-1)).eval₂
      (Int.castRingHom ℝ) x * z^(v.a-1) := by
    rw [firstRowPlethysm_eval, completeWeight_eq_sum_piAntidiag]
    refine mul_nonneg (sum_nonneg (fun _ _ ↦ prod_nonneg (fun _ _ ↦ ?_))) (pow_nonneg hz _)
    exact pow_nonneg (prod_nonneg (fun i _ ↦ pow_nonneg (hx i).le _)) _
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (hAdams_one_eval_le (fun i ↦ (hx i).le) hdesc)
      (mul_nonneg (Nat.cast_nonneg _) hP₀))
    (firstRowPlethysm_eval_mul_pow_le_euler (fun i ↦ (hx i).le) hz hsmall)
    hE₀ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hP₀)
      (hH₀.trans (hAdams_one_eval_le (fun i ↦ (hx i).le) hdesc)))

end

end Foulkes.FixedScale.Parts
