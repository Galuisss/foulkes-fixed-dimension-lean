import Foulkes.Parts.SourceEvaluation
import Foulkes.FixedScale.Uncapped.Cutoff

namespace Foulkes.FixedScale.Transition.ActiveUpper

open Finset Real MvPolynomial Foulkes.Finite Foulkes.TailStability Parts Uncapped
open scoped Classical

noncomputable section

private theorem staircase_perm_le {k : ℕ} {x : Fin k → ℝ}
    (hx : ∀ i, 0 < x i) (hdesc : Antitone x) (p : Equiv.Perm (Fin k)) :
    (∏ i, x i ^ weightStaircase k (p i)) ≤ ∏ i, x i ^ weightStaircase k i := by
  let f (i : Fin k) := log (x i)
  let g (i : Fin k) : ℝ := weightStaircase k i
  have hf : Antitone f := fun _ j hij ↦ log_le_log (hx j) (hdesc hij)
  have hg : Antitone g := fun _ _ hij ↦ by
    unfold g
    exact_mod_cast (weightStaircase_strictAnti k).antitone hij
  have h := (hf.monovary hg).sum_mul_comp_perm_le_sum_mul (σ:=p)
  have he (s : Equiv.Perm (Fin k)) : (∏ i, x i^weightStaircase k (s i)) = exp (∑ i, f i*g (s i)) := by
    rw [exp_sum]
    refine prod_congr rfl fun i _ ↦ ?_
    unfold f g
    rw [mul_comm,exp_nat_mul,exp_log (hx i)]
  rw [he p,show (∏ i, x i^weightStaircase k i) = exp (∑ i, f i*g i) from he (.refl _)]
  exact exp_le_exp.mpr h

/-- Any coefficientwise nonnegative tail polynomial has a positive-point
bound with a fixed Weyl prefactor. -/
theorem read_mul_weight_le_eval {r : ℕ} (q : Configuration r) {f : P (r+2)}
    (hf : AbsDominated f f) {y : Fin (r+2) → ℝ} (hy : ∀ i, 0 < y i) (hd : Antitone y) :
    read q f*(∏ i, y i^q.rows i.succ) ≤
      ((r+2).factorial:ℝ)*(∏ i, (1+y i))*f.eval₂ (Int.castRingHom ℝ) y := by
  let k := r+2
  let E : P k := ∏ i : Fin k, (1+X i)
  let Δ : P k := ∑ p : Equiv.Perm (Fin k),
    monomial (stripExponent (fun i ↦ weightStaircase k (p i))) 1
  let w := stripExponent (fun i : Fin k ↦ q.rows i.succ+weightStaircase k i)
  let D := ∏ i : Fin k, y i^weightStaircase k i
  let ev := eval₂Hom (Int.castRingHom ℝ) y
  have hE : AbsDominated (∏ i : Fin k, (1-X i)) E := by
    apply AbsDominated.prod
    intro i _
    rw [sub_eq_add_neg]
    exact (AbsDominated.self (fun e ↦ by rw [coeff_one]; split <;> norm_num)).add
      ((AbsDominated.monomial (Finsupp.single i 1) (by norm_num : |(1:ℤ)| ≤ 1)).neg)
  have hΔ : AbsDominated (stripAlternant (weightStaircase k)) Δ := by
    apply AbsDominated.sum
    intro p _
    apply AbsDominated.monomial
    rcases Int.units_eq_one_or p.sign with h|h <;> simp [h]
  have h := ((hE.mul hf).mul hΔ).coeff_mul_weight_le_eval (fun i ↦ (hy i).le) w
  simp only [w,stripExponent_apply,pow_add,prod_mul_distrib] at h
  change |read q f| * ((∏ i, y i^q.rows i.succ)*D) ≤ ev (E*f*Δ) at h
  have hD : 0 < D := prod_pos (fun i _ ↦ pow_pos (hy i) _)
  have hw : 0 ≤ ∏ i, y i^q.rows i.succ := prod_nonneg (fun i _ ↦ pow_nonneg (hy i).le _)
  have hEvalE : ev E = ∏ i, (1+y i) := by simp [E,ev,k]
  have hEvalE₀ : 0 ≤ ev E := by
    rw [hEvalE]
    exact prod_nonneg fun i _ ↦ add_nonneg zero_le_one (hy i).le
  have hEvalF₀ : 0 ≤ ev f := by
    have h := hf.coeff_mul_weight_le_eval (fun i ↦ (hy i).le) 0
    exact (mul_nonneg (abs_nonneg _) (prod_nonneg (fun i _ ↦ pow_nonneg (hy i).le _))).trans h
  have hEvalΔ : ev Δ = ∑ p : Equiv.Perm (Fin k), ∏ i, y i^weightStaircase k (p i) := by
    unfold Δ
    rw [map_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    change MvPolynomial.eval₂ _ _ (monomial _ _) = _
    rw [eval₂_monomial,map_one,one_mul,Finsupp.prod_pow]
    simp only [stripExponent_apply]
  have hEvalΔ' : ev Δ ≤ (k.factorial:ℝ)*D := by
    rw [hEvalΔ]
    exact (sum_le_sum (g:=fun _ ↦ D) (fun p _ ↦ staircase_perm_le hy hd p)).trans_eq
      (by simp [Fintype.card_perm,nsmul_eq_mul,k])
  apply le_of_mul_le_mul_right _ hD
  calc
    (read q f*(∏ i, y i^q.rows i.succ))*D ≤ |read q f| * ((∏ i, y i^q.rows i.succ)*D) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hw hD.le)
    _ ≤ ev (E*f*Δ) := h
    _ ≤ ev E*ev f*((k.factorial:ℝ)*D) := by
      simp only [map_mul]
      exact mul_le_mul_of_nonneg_left hEvalΔ' (mul_nonneg hEvalE₀ hEvalF₀)
    _ = _ := by
      rw [hEvalE]
      change (∏ i, (1+y i))*ev f*((k.factorial:ℝ)*D) = (k.factorial:ℝ)*(∏ i, (1+y i))*ev f*D
      ring

theorem M_eval_le {r : ℕ} (q : Configuration r) (hq : q.Legal) {n d : ℕ}
    (hn : q.a ≤ n) (hd : q.a ≤ d) {y : Fin (r+2) → ℝ} (hy : ∀ i, 0 < y i) (hdesc : Antitone y) :
    q.M n d * (∏ i, y i^q.rows i.succ) ≤ ((r+2).factorial:ℝ)*(∏ i, (1+y i))*
      (firstRowPlethysm (r+2) d n).eval₂ (Int.castRingHom ℝ) y := by
  rw [M_eq q hq hn hd]
  apply read_mul_weight_le_eval q _ hy hdesc
  unfold firstRowPlethysm
  apply nonneg_completeWeight
  intro s e
  rw [innerWeight,coeff_monomial]
  split <;> norm_num

end
end Foulkes.FixedScale.Transition.ActiveUpper
