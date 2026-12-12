import Foulkes.Parts.ShortTail
import Foulkes.FixedScale.FarSource

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

namespace Foulkes.FixedScale.Uncapped

open Parts

noncomputable section

variable {σ : Type*}

def AbsDominated (p q : MvPolynomial σ ℤ) : Prop := ∀ e, |p.coeff e| ≤ q.coeff e

theorem AbsDominated.nonneg {p q : MvPolynomial σ ℤ} (h : AbsDominated p q) (e : σ →₀ ℕ) :
    0 ≤ q.coeff e := (abs_nonneg _).trans (h e)

theorem AbsDominated.self {p : MvPolynomial σ ℤ} (h : ∀ e, 0 ≤ p.coeff e) : AbsDominated p p :=
  fun e ↦ (abs_of_nonneg (h e)).le

theorem AbsDominated.monomial (m : σ →₀ ℕ) {c d : ℤ} (h : |c| ≤ d) :
    AbsDominated (monomial m c) (monomial m d) := by
  intro e
  by_cases he : m = e <;> simp [coeff_monomial,he,h]

theorem AbsDominated.add {p q p' q' : MvPolynomial σ ℤ}
    (hp : AbsDominated p q) (hp' : AbsDominated p' q') : AbsDominated (p+p') (q+q') := by
  intro e
  simp only [AddMonoidAlgebra.coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (hp e) (hp' e))

theorem AbsDominated.mul {p q p' q' : MvPolynomial σ ℤ}
    (hp : AbsDominated p q) (hp' : AbsDominated p' q') : AbsDominated (p*p') (q*q') := by
  intro e
  rw [coeff_mul,coeff_mul]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul (hp _) (hp' _) (abs_nonneg _) (hp.nonneg _)

theorem AbsDominated.sum {A : Type*} (s : Finset A) (p q : A → MvPolynomial σ ℤ)
    (h : ∀ a ∈ s, AbsDominated (p a) (q a)) : AbsDominated (∑ a ∈ s, p a) (∑ a ∈ s, q a) := by
  intro e
  simp only [coeff_sum]
  exact (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a ha ↦ h a ha e))

theorem AbsDominated.prod {A : Type*} (s : Finset A) (p q : A → MvPolynomial σ ℤ)
    (h : ∀ a ∈ s, AbsDominated (p a) (q a)) : AbsDominated (∏ a ∈ s, p a) (∏ a ∈ s, q a) := by
  induction s using Finset.induction with
  | empty =>
    rw [prod_empty,prod_empty]
    exact AbsDominated.self (fun _ ↦ by rw [coeff_one]; split <;> norm_num)
  | insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih (fun b hb ↦ h b (mem_insert_of_mem hb)))

theorem AbsDominated.neg {p q : MvPolynomial σ ℤ} (hp : AbsDominated p q) :
    AbsDominated (-p) q := by
  intro e
  change |-(p.coeff e)| ≤ _
  simpa only [abs_neg] using hp e

/-- A weighted absolute coefficient is no larger than the value of
any nonnegative coefficientwise majorant. -/
theorem AbsDominated.coeff_mul_weight_le_eval [Fintype σ] {p q : MvPolynomial σ ℤ}
    (h : AbsDominated p q) {v : σ → ℝ} (hv : ∀ i, 0 ≤ v i) (e : σ →₀ ℕ) :
    |(p.coeff e : ℝ)| * (∏ i, v i^e i) ≤ q.eval₂ (Int.castRingHom ℝ) v := by
  have hq : (|(p.coeff e : ℝ)| : ℝ) ≤ q.coeff e := by exact_mod_cast h e
  refine (mul_le_mul_of_nonneg_right hq (Finset.prod_nonneg (fun i _ ↦ pow_nonneg (hv i) _))).trans ?_
  rw [MvPolynomial.eval₂_eq']
  change _ ≤ ∑ m ∈ q.support, (q.coeff m : ℝ)*(∏ i, v i^m i)
  by_cases he : e ∈ q.support
  · exact Finset.single_le_sum (f := fun m ↦ (q.coeff m : ℝ)*(∏ i, v i^m i)) (fun m _ ↦
      mul_nonneg (by exact_mod_cast h.nonneg m) (Finset.prod_nonneg (fun i _ ↦ pow_nonneg (hv i) _))) he
  · have he' : q.coeff e = 0 := by simpa [mem_support_iff] using he
    rw [he',Int.cast_zero,zero_mul]
    exact Finset.sum_nonneg (fun m _ ↦
      mul_nonneg (by exact_mod_cast h.nonneg m) (Finset.prod_nonneg (fun i _ ↦ pow_nonneg (hv i) _)))

private theorem absDom_one_sub_monomial (m : σ →₀ ℕ) :
    AbsDominated ((1 : MvPolynomial σ ℤ)-monomial m 1) (1+monomial m 1) := by
  rw [sub_eq_add_neg]
  exact (AbsDominated.self (fun e ↦ by rw [coeff_one]; split <;> norm_num)).add
    ((AbsDominated.monomial m (show |(1 : ℤ)| ≤ 1 by norm_num)).neg)

private def unsignedTailAlternant (t : ℕ) : P (t+1) :=
  ∑ π : Equiv.Perm (Fin t),
    monomial (Finsupp.mapDomain Fin.succ (stripExponent (fun j ↦ weightStaircase t (π j)))) 1

private theorem tailAlternant_majorized (t : ℕ) : AbsDominated (tailAlternant t) (unsignedTailAlternant t) := by
  unfold tailAlternant unsignedTailAlternant stripAlternant
  simp only [map_sum,rename_monomial]
  apply AbsDominated.sum
  intro π _
  apply AbsDominated.monomial
  rcases Int.units_eq_one_or π.sign with hs | hs <;> simp [hs]

def weylMajorant (t : ℕ) : P (t+1) :=
  (∏ i : Fin (t+1), (1+radialRegrade t (X i)))*
    (∏ i : Fin t, (1+X i.succ))*unsignedTailAlternant t

theorem shiftedWeyl_majorized (t : ℕ) :
    AbsDominated (radialEuler t*tailEuler t*tailAlternant t) (weylMajorant t) := by
  unfold weylMajorant radialEuler tailEuler
  refine ((AbsDominated.prod _ _ _ (fun i _ ↦ ?_)).mul
    (AbsDominated.prod _ _ _ (fun i _ ↦ ?_))).mul (tailAlternant_majorized t)
  · change AbsDominated (1-radialRegrade t (monomial (Finsupp.single i 1) 1))
      (1+radialRegrade t (monomial (Finsupp.single i 1) 1))
    rw [radialRegrade_monomial]
    exact absDom_one_sub_monomial _
  · exact absDom_one_sub_monomial (Finsupp.single i.succ 1)

theorem weylMajorant_eval_le (t : ℕ) {v : Fin (t+1) → ℝ}
    (h₀ : ∀ i, 0 ≤ v i) (h₁ : ∀ i, v i ≤ 1) :
    (weylMajorant t).eval₂ (Int.castRingHom ℝ) v ≤ (2 : ℝ)^(2*t+1)*t.factorial := by
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) v
  have hmono (m : Fin (t+1) →₀ ℕ) : 0 ≤ ev (monomial m 1) ∧ ev (monomial m 1) ≤ 1 := by
    change 0 ≤ MvPolynomial.eval₂ _ _ (monomial m 1) ∧ MvPolynomial.eval₂ _ _ (monomial m 1) ≤ 1
    rw [eval₂_monomial,map_one,one_mul,Finsupp.prod_pow]
    exact ⟨prod_nonneg (fun i _ ↦ pow_nonneg (h₀ i) _),
      prod_le_one₀ (fun i _ ↦ pow_nonneg (h₀ i) _) (fun i _ ↦ pow_le_one₀ (h₀ i) (h₁ i))⟩
  have hQ (i : Fin (t+1)) : 0 ≤ ev (radialRegrade t (X i)) ∧ ev (radialRegrade t (X i)) ≤ 1 := by
    change 0 ≤ ev (radialRegrade t (monomial (Finsupp.single i 1) 1)) ∧
      ev (radialRegrade t (monomial (Finsupp.single i 1) 1)) ≤ 1
    rw [radialRegrade_monomial]
    exact hmono _
  unfold weylMajorant unsignedTailAlternant
  change ev _ ≤ _
  simp only [map_mul,map_prod,map_add,map_one,map_sum]
  have hL : (∏ i : Fin (t+1), (1+ev (radialRegrade t (X i)))) ≤ (2 : ℝ)^(t+1) := by
    rw [show (2 : ℝ)^(t+1) = ∏ _ : Fin (t+1), (2 : ℝ) from by simp]
    exact Finset.prod_le_prod₀ (fun i _ ↦ by have := (hQ i).1; positivity)
      (fun i _ ↦ by linarith only [(hQ i).2])
  have hR : (∏ i : Fin t, (1+ev (X i.succ))) ≤ (2 : ℝ)^t := by
    rw [show (2 : ℝ)^t = ∏ _ : Fin t, (2 : ℝ) from by simp]
    refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
    · change 0 ≤ 1+MvPolynomial.eval₂ _ _ (X i.succ)
      rw [eval₂_X]
      linarith only [h₀ i.succ]
    · change 1+MvPolynomial.eval₂ _ _ (X i.succ) ≤ 2
      rw [eval₂_X]
      linarith only [h₁ i.succ]
  have hW : (∑ π : Equiv.Perm (Fin t),
      ev (monomial (Finsupp.mapDomain Fin.succ (stripExponent (fun j ↦ weightStaircase t (π j)))) 1)) ≤ t.factorial := by
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ (hmono _).2)).trans_eq ?_
    simp [Fintype.card_perm]
  calc
    _ ≤ (2 : ℝ)^(t+1)*(2 : ℝ)^t*t.factorial := by
      refine mul_le_mul (mul_le_mul hL hR ?_ (by positivity)) hW ?_ (by positivity)
      · exact Finset.prod_nonneg (fun i _ ↦ by
          change 0 ≤ 1+MvPolynomial.eval₂ _ _ (X i.succ)
          rw [eval₂_X]
          linarith only [h₀ i.succ])
      · exact Finset.sum_nonneg (fun _ _ ↦ (hmono _).1)
    _ = _ := by rw [← pow_add,show t+1+t = 2*t+1 by omega]

end
end Foulkes.FixedScale.Uncapped
