import Foulkes.FixedScale.BinaryBernoulliMode
import Mathlib.Algebra.Polynomial.Derivative

namespace Foulkes.FixedScale

open Polynomial Filter MeasureTheory

local instance : Fact (0 < (2 : ℝ) * Real.pi) :=
  ⟨mul_pos (by norm_num) Real.pi_pos⟩

noncomputable def bernoulliCountPolynomial {ι : Type*} (s : Finset ι) (p : ι → ℝ) : ℝ[X] :=
  ∏ i ∈ s, (C (1-p i)+C (p i)*X)

noncomputable def bernoulliCountMass {ι : Type*} (s : Finset ι) (p : ι → ℝ) (k : ℤ) : ℝ :=
  if k < 0 then 0 else (bernoulliCountPolynomial s p).coeff k.toNat

theorem bernoulliCountMass_natCast {ι : Type*} (s : Finset ι) (p : ι → ℝ) (k : ℕ) :
    bernoulliCountMass s p (k : ℤ) = (bernoulliCountPolynomial s p).coeff k := by
  simp [bernoulliCountMass]

theorem bernoulliCountMass_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    (p : ι → ℝ) (k : ℤ) :
    bernoulliCountMass (insert i s) p k =
      (1-p i)*bernoulliCountMass s p k+p i*bernoulliCountMass s p (k-1) := by
  have hpoly : bernoulliCountPolynomial (insert i s) p =
      C (1-p i)*bernoulliCountPolynomial s p+C (p i)*(bernoulliCountPolynomial s p*X) := by
    rw [bernoulliCountPolynomial, Finset.prod_insert hi, add_mul, mul_assoc]
    change _ + C (p i) * (X * bernoulliCountPolynomial s p) = _
    rw [mul_comm X (bernoulliCountPolynomial s p)]
    rfl
  by_cases hk : k < 0
  · simp [bernoulliCountMass, hk, show k-1 < 0 by omega]
  lift k to ℕ using le_of_not_gt hk
  cases k with
  | zero =>
    simp [bernoulliCountMass, hpoly]
  | succ k =>
    have he : ((k+1 : ℕ) : ℤ)-1 = (k : ℤ) := by omega
    rw [he, bernoulliCountMass_natCast, bernoulliCountMass_natCast, bernoulliCountMass_natCast,
      hpoly, coeff_add, coeff_C_mul, coeff_C_mul, coeff_mul_X]

private theorem bernoulliCountMass_empty {ι : Type*} (p : ι → ℝ) (k : ℤ) :
    bernoulliCountMass ∅ p k = if k = 0 then 1 else 0 := by
  by_cases hk : k < 0
  · simp [bernoulliCountMass, hk, hk.ne]
  have hk₀ : 0 ≤ k := le_of_not_gt hk
  lift k to ℕ using hk₀
  simp [bernoulliCountMass, bernoulliCountPolynomial, Polynomial.coeff_one]

theorem bernoulliCountMass_support {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp : ∀ i ∈ s, p i ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ k : ℤ, (0 ≤ k ∧ k ≤ s.card → 0 < bernoulliCountMass s p k) ∧
       (¬(0 ≤ k ∧ k ≤ s.card) → bernoulliCountMass s p k = 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    by_cases hk : k = 0
    · simp [hk, bernoulliCountMass_empty]
    · have hk' : ¬(0 ≤ k ∧ k ≤ 0) := by omega
      simp [hk, hk', bernoulliCountMass_empty]
  | @insert i s hi ih =>
    intro k
    have hip := hp i (Finset.mem_insert_self _ _)
    have hs := ih fun j hj ↦ hp j (Finset.mem_insert_of_mem hj)
    rw [Finset.card_insert_of_notMem hi, bernoulliCountMass_insert hi]
    push_cast
    have hs₀ (j : ℤ) : 0 ≤ bernoulliCountMass s p j := by
      by_cases hj : 0 ≤ j ∧ j ≤ s.card
      · exact ((hs j).1 hj).le
      · rw [(hs j).2 hj]
    constructor
    · intro hk
      by_cases hk₀ : k = 0
      · exact add_pos_of_pos_of_nonneg
          (mul_pos (sub_pos.mpr hip.2) ((hs k).1 (by subst k; omega)))
          (mul_nonneg hip.1.le (hs₀ _))
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hip.2.le) (hs₀ k))
          (mul_pos hip.1 ((hs (k-1)).1 (by omega)))
    · intro hk
      have hk₀ : ¬(0 ≤ k ∧ k ≤ s.card) := by omega
      have hk₁ : ¬(0 ≤ k-1 ∧ k-1 ≤ s.card) := by omega
      rw [(hs k).2 hk₀, (hs (k-1)).2 hk₁, mul_zero, mul_zero, add_zero]

theorem bernoulliCountMass_nonneg {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp : ∀ i ∈ s, p i ∈ Set.Ioo (0 : ℝ) 1) (k : ℤ) : 0 ≤ bernoulliCountMass s p k := by
  by_cases hk : 0 ≤ k ∧ k ≤ s.card
  · exact ((bernoulliCountMass_support s hp k).1 hk).le
  · rw [(bernoulliCountMass_support s hp k).2 hk]

/-- The count law stays log-concave after each Bernoulli convolution. -/
theorem bernoulliCountMass_logConcave {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp : ∀ i ∈ s, p i ∈ Set.Ioo (0 : ℝ) 1) (k : ℤ) :
    bernoulliCountMass s p (k-1)*bernoulliCountMass s p (k+1) ≤ (bernoulliCountMass s p k)^2 := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    have ho : k-1 ≠ 0 ∨ k+1 ≠ 0 := by omega
    rcases ho with hh | hh
    · simp only [bernoulliCountMass_empty, ite_eq_right hh, zero_mul]; positivity
    · simp only [bernoulliCountMass_empty, ite_eq_right hh, mul_zero]; positivity
  | @insert i s hi ih =>
    have hip := hp i (Finset.mem_insert_self _ _)
    have hs : ∀ j ∈ s, p j ∈ Set.Ioo (0 : ℝ) 1 := fun j hj ↦ hp j (Finset.mem_insert_of_mem hj)
    let m := bernoulliCountMass s p
    let x := p i
    have hx : 0 < x := hip.1
    have hx' : 0 < 1-x := sub_pos.mpr hip.2
    have hpos (j : ℤ) : 0 ≤ m j := bernoulliCountMass_nonneg s hs j
    have hprev : m (k-2)*m k ≤ (m (k-1))^2 := by
      simpa only [show k-1-1=k-2 by ring, show k-1+1=k by ring] using ih hs (k-1)
    have hnext : m (k-1)*m (k+1) ≤ (m k)^2 := ih hs k
    have hcross : m (k-2)*m (k+1) ≤ m (k-1)*m k := by
      by_cases h₀ : 0 ≤ k-2 ∧ k+1 ≤ s.card
      · have h₁ : 0 < m (k-1) := (bernoulliCountMass_support s hs _).1 (by omega)
        have h₂ : 0 < m k := (bernoulliCountMass_support s hs _).1 (by omega)
        apply le_of_mul_le_mul_right _ (mul_pos h₁ h₂)
        have hprod := mul_le_mul hprev hnext (mul_nonneg (hpos _) (hpos _)) (sq_nonneg _)
        linarith only [show m (k-2) * m (k+1) * (m (k-1) * m k) =
            (m (k-2)*m k)*(m (k-1)*m (k+1)) by ring,
          show m (k-1) * m k * (m (k-1) * m k) = (m (k-1))^2*(m k)^2 by ring, hprod]
      · by_cases h₁ : 0 ≤ k-2 ∧ k-2 ≤ s.card
        · have hz : m (k+1) = 0 := (bernoulliCountMass_support s hs _).2 (by omega)
          rw [hz, mul_zero]
          exact mul_nonneg (hpos _) (hpos _)
        · have hz : m (k-2) = 0 := (bernoulliCountMass_support s hs _).2 h₁
          rw [hz, zero_mul]
          exact mul_nonneg (hpos _) (hpos _)
    simp only [bernoulliCountMass_insert hi, show k-1-1=k-2 by ring, show k+1-1=k by ring]
    change ((1-x)*m (k-1)+x*m (k-2))*((1-x)*m (k+1)+x*m k) ≤
      ((1-x)*m k+x*m (k-1))^2
    nlinarith only [mul_le_mul_of_nonneg_left hprev (sq_nonneg x),
      mul_le_mul_of_nonneg_left hnext (sq_nonneg (1-x)),
      mul_le_mul_of_nonneg_left hcross (mul_nonneg hx.le hx'.le)]

theorem bernoulliCountPolynomial_derivative {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p : ι → ℝ) :
    (bernoulliCountPolynomial s p).derivative =
      ∑ i ∈ s, C (p i) * bernoulliCountPolynomial (s.erase i) p := by
  unfold bernoulliCountPolynomial
  rw [derivative_prod_finset]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [derivative_add, derivative_C, derivative_mul, derivative_X, zero_mul,
    mul_one, zero_add]
  exact mul_comm _ _

theorem bernoulliCountMass_weighted_deletion {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p : ι → ℝ) (k : ℕ) :
    (∑ i ∈ s, p i * bernoulliCountMass (s.erase i) p (k : ℤ)) =
      ((k : ℝ)+1)*bernoulliCountMass s p ((k+1 : ℕ) : ℤ) := by
  have h := congrArg (fun f : ℝ[X] ↦ f.coeff k) (bernoulliCountPolynomial_derivative s p)
  simp_rw [bernoulliCountMass_natCast]
  simpa only [coeff_derivative, finsetSum_coeff, coeff_C_mul, Nat.cast_succ,
    mul_comm ((k : ℝ)+1)] using h.symm

theorem bernoulliCountMass_erase {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {i : ι} (hi : i ∈ s) (p : ι → ℝ) (k : ℤ) :
    bernoulliCountMass s p k =
      (1-p i)*bernoulliCountMass (s.erase i) p k+p i*bernoulliCountMass (s.erase i) p (k-1) := by
  simpa only [Finset.insert_erase hi] using
    bernoulliCountMass_insert (Finset.notMem_erase i s) p k

theorem bernoulliCountMass_integerMean_local_mode {ι : Type*} (s : Finset ι) {p : ι → ℝ} {n : ℕ}
    (hp : ∀ i ∈ s, p i ∈ Set.Ioo (0 : ℝ) 1) (hn₀ : 0 < n) (hn : n < s.card)
    (hmean : ∑ i ∈ s, p i = (n : ℝ)) :
    bernoulliCountMass s p ((n : ℤ)-1) ≤ bernoulliCountMass s p (n : ℤ) ∧
      bernoulliCountMass s p ((n : ℤ)+1) ≤ bernoulliCountMass s p (n : ℤ) := by
  classical
  let m := bernoulliCountMass s p
  let m' (i : s) := bernoulliCountMass (s.erase i.val) p
  have hd (i : s) (k : ℤ) : m k = (1-p i.val)*m' i k+p i.val*m' i (k-1) :=
    bernoulliCountMass_erase i.property p k
  have hs (i : s) (k : ℤ) : 0 ≤ k → k ≤ (s.erase i.val).card → 0 < m' i k := by
    intro hk hk'
    exact (bernoulliCountMass_support _ (fun j hj ↦ hp j (Finset.mem_of_mem_erase hj)) k).1 ⟨hk,hk'⟩
  have hlc (i : s) (k : ℤ) : m' i (k-1)*m' i (k+1) ≤ (m' i k)^2 :=
    bernoulliCountMass_logConcave _ (fun j hj ↦ hp j (Finset.mem_of_mem_erase hj)) k
  have hnon : s.Nonempty := Finset.card_pos.mp (hn₀.trans hn)
  have : Nonempty s := hnon.to_subtype
  refine bernoulli_integerMean_local_mode (fun i : s ↦ p i.val)
    (fun i ↦ m' i ((n : ℤ)-2)) (fun i ↦ m' i ((n : ℤ)-1)) (fun i ↦ m' i (n : ℤ))
    (fun i ↦ m' i ((n : ℤ)+1)) (fun i ↦ hp i.val i.property) ?_ ?_ (fun i ↦ hlc i n)
    ?_ (fun i ↦ hd i (n : ℤ)) ?_ ?_
  · intro i
    have hcard := Finset.card_erase_of_mem i.property
    exact ⟨hs i _ (by omega) (by omega), hs i _ (by positivity) (by omega)⟩
  · intro i
    simpa only [show (n : ℤ)-1-1=(n : ℤ)-2 by ring, show (n : ℤ)-1+1=(n : ℤ) by ring] using
      hlc i ((n : ℤ)-1)
  · intro i
    simpa only [show (n : ℤ)-1-1=(n : ℤ)-2 by ring] using hd i ((n : ℤ)-1)
  · intro i
    simpa only [show (n : ℤ)+1-1=(n : ℤ) by ring] using hd i ((n : ℤ)+1)
  · have he (i : s) : p i.val*(1-p i.val)*(m' i (n : ℤ)-m' i ((n : ℤ)-1)) =
        p i.val*m (n : ℤ)-p i.val*m' i ((n : ℤ)-1) := by
      rw [hd i (n : ℤ)]
      ring
    simp_rw [he, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.univ_eq_attach, m']
    rw [Finset.sum_attach s p,
      Finset.sum_attach s (fun i ↦ p i*bernoulliCountMass (s.erase i) p ((n : ℤ)-1)), hmean]
    have hweighted := bernoulliCountMass_weighted_deletion s p (n-1)
    have hkn : ((n-1 : ℕ) : ℝ)+1 = (n : ℝ) := by exact_mod_cast (Nat.sub_add_cancel hn₀)
    have hki : ((n-1 : ℕ) : ℤ) = (n : ℤ)-1 := by omega
    have hin : ((n-1+1 : ℕ) : ℤ) = (n : ℤ) := by omega
    rw [hkn, hki, hin] at hweighted
    change (n : ℝ) * bernoulliCountMass s p (n : ℤ) - _ = 0
    rw [hweighted, sub_self]

theorem bernoulliCountMass_integerMean_mode {ι : Type*} (s : Finset ι)
    {p : ι → ℝ} {n : ℕ} (hp : ∀ i ∈ s, p i ∈ Set.Ioo (0 : ℝ) 1)
    (hn₀ : 0 < n) (hn : n < s.card) (hmean : ∑ i ∈ s, p i = (n : ℝ))
    {k : ℤ} (hk₀ : 0 ≤ k) (hk : k ≤ s.card) :
    bernoulliCountMass s p k ≤ bernoulliCountMass s p (n : ℤ) := by
  obtain ⟨hleft,hright⟩ := bernoulliCountMass_integerMean_local_mode s hp hn₀ hn hmean
  apply logConcave_global_mode (m := bernoulliCountMass s p)
    (a := 0) (b := (s.card : ℤ)) (n := (n : ℤ)) (by positivity) (by exact_mod_cast hn.le)
    (fun j hj ↦ (bernoulliCountMass_support s hp j).1 hj)
    (bernoulliCountMass_logConcave s hp) hleft hright k ⟨hk₀,hk⟩

@[simp]
theorem bernoulliCountPolynomial_eval_one {ι : Type*} (s : Finset ι) (p : ι → ℝ) :
    (bernoulliCountPolynomial s p).eval 1 = 1 := by
  simp [bernoulliCountPolynomial, eval_prod]

theorem bernoulliCountPolynomial_derivative_eval_one {ι : Type*} (s : Finset ι) (p : ι → ℝ) :
    (bernoulliCountPolynomial s p).derivative.eval 1 = ∑ i ∈ s, p i := by
  classical
  rw [bernoulliCountPolynomial_derivative, eval_finsetSum]
  simp

theorem bernoulliCountPolynomial_derivative_derivative_eval_one {ι : Type*} (s : Finset ι)
    (p : ι → ℝ) :
    (bernoulliCountPolynomial s p).derivative.derivative.eval 1 =
      (∑ i ∈ s, p i)^2 - ∑ i ∈ s, (p i)^2 := by
  classical
  simp only [bernoulliCountPolynomial_derivative s p, derivative_sum, derivative_C_mul,
    eval_finsetSum, eval_mul, eval_C, bernoulliCountPolynomial_derivative_eval_one]
  have he (i : ι) (hi : i ∈ s) : ∑ j ∈ s.erase i, p j = (∑ j ∈ s, p j) - p i :=
    eq_sub_of_add_eq (Finset.sum_erase_add s p hi)
  calc
    ∑ i ∈ s, p i * ∑ j ∈ s.erase i, p j =
        ∑ i ∈ s, (p i*(∑ j ∈ s, p j)-(p i)^2) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [he i hi]
      ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_mul, pow_two]

private theorem bernoulliCountPolynomial_expand {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp : ∀ i ∈ s, p i ∈ Set.Ioo (0 : ℝ) 1) :
    bernoulliCountPolynomial s p =
      ∑ k ∈ Finset.range (s.card+1), monomial k (bernoulliCountMass s p (k : ℤ)) := by
  have hdeg : (bernoulliCountPolynomial s p).natDegree ≤ s.card := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [← bernoulliCountMass_natCast]
    exact (bernoulliCountMass_support s hp _).2 (by omega)
  simp_rw [bernoulliCountMass_natCast]
  exact (bernoulliCountPolynomial s p).as_sum_range' _ (Nat.lt_succ_of_le hdeg)

theorem bernoulliCountMass_total {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp : ∀ i ∈ s, p i ∈ Set.Ioo (0 : ℝ) 1) :
    (∑ k ∈ Finset.range (s.card+1), bernoulliCountMass s p (k : ℤ)) = 1 := by
  conv_rhs => rw [← bernoulliCountPolynomial_eval_one s p, bernoulliCountPolynomial_expand s hp]
  simp [eval_finsetSum]

theorem bernoulliCountMass_mean {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp : ∀ i ∈ s, p i ∈ Set.Ioo (0 : ℝ) 1) :
    (∑ k ∈ Finset.range (s.card+1), bernoulliCountMass s p (k : ℤ)*(k : ℝ)) =
      ∑ i ∈ s, p i := by
  conv_rhs =>
    rw [← bernoulliCountPolynomial_derivative_eval_one, bernoulliCountPolynomial_expand s hp]
  simp [derivative_monomial, eval_finsetSum]

theorem bernoulliCountMass_second_factorial_moment {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp : ∀ i ∈ s, p i ∈ Set.Ioo (0 : ℝ) 1) :
    (∑ k ∈ Finset.range (s.card+1), bernoulliCountMass s p (k : ℤ)*(k : ℝ)*((k : ℝ)-1)) =
      (∑ i ∈ s, p i)^2 - ∑ i ∈ s, (p i)^2 := by
  conv_rhs =>
    rw [← bernoulliCountPolynomial_derivative_derivative_eval_one, bernoulliCountPolynomial_expand s hp]
  simp only [derivative_sum, derivative_monomial, eval_finsetSum, eval_monomial, one_pow, mul_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel]
    push_cast
    ring

theorem bernoulliCountMass_variance {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp : ∀ i ∈ s, p i ∈ Set.Ioo (0 : ℝ) 1) :
    (∑ k ∈ Finset.range (s.card+1),
      ((k : ℝ)-(∑ i ∈ s, p i))^2*bernoulliCountMass s p (k : ℤ)) =
      ∑ i ∈ s, p i*(1-p i) := by
  let μ := ∑ i ∈ s, p i
  let m := bernoulliCountMass s p
  have he (k : ℕ) : ((k : ℝ)-μ)^2*m (k : ℤ) =
      (m (k : ℤ)*(k : ℝ)*((k : ℝ)-1) + (1-2*μ)*(m (k : ℤ)*(k : ℝ))) + μ^2*m (k : ℤ) := by ring
  change (∑ k ∈ Finset.range (s.card+1), ((k : ℝ)-μ)^2*m (k : ℤ)) = _
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [bernoulliCountMass_second_factorial_moment s hp, bernoulliCountMass_mean s hp,
    bernoulliCountMass_total s hp]
  have hterm (i : ι) : p i*(1-p i) = p i-(p i)^2 := by ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  change μ^2 - _ + (1-2*μ)*μ + μ^2*1 = μ - _
  ring

/-- At an interior integer mean, the count mass is bounded below by
a constant times the reciprocal square root of the variance. -/
theorem bernoulliCountMass_integerMean_lower {ι : Type*} (s : Finset ι)
    {p : ι → ℝ} {n R : ℕ} (hp : ∀ i ∈ s, p i ∈ Set.Ioo (0 : ℝ) 1)
    (hn₀ : 0 < n) (hn : n < s.card) (hmean : ∑ i ∈ s, p i = (n : ℝ))
    (hR : 0 < R) (hvar : ∑ i ∈ s, p i*(1-p i) ≤ (R : ℝ)^2/2) :
    1/(2*(2*(R : ℝ)+1)) ≤ bernoulliCountMass s p (n : ℤ) := by
  refine mode_mass_lower (N := s.card+1) (m := fun k ↦ bernoulliCountMass s p (k : ℤ)) hR
    (fun k _ ↦ bernoulliCountMass_nonneg s hp (k : ℤ)) (bernoulliCountMass_total s hp)
    ?_ ?_ (by omega)
  · rw [← hmean, bernoulliCountMass_variance s hp]
    exact hvar
  · intro k hk
    exact bernoulliCountMass_integerMean_mode s hp hn₀ hn hmean (by positivity)
      (by exact_mod_cast (Nat.le_of_lt_succ hk))

theorem geometricBernoulliCount_zero_eq_countMass {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    (d n : ℕ) :
    geometricBernoulliCount a q d n 0 =
      (bernoulliCountMass (Finset.range (d+n)) (geometricProbability a q) (n : ℤ) : ℂ) := by
  let s := Finset.range (d+n)
  let p := geometricProbability a q
  let m := bernoulliCountMass s p
  have hp (j : ℕ) (_ : j ∈ s) : p j ∈ Set.Ioo (0 : ℝ) 1 := by
    have hw : 0 < a*q^j := mul_pos ha (pow_pos hq _)
    exact ⟨div_pos hw (by positivity),
      (div_lt_one (by positivity : 0 < 1+a*q^j)).2 (by linarith)⟩
  have hpoint (t : Angle) : (∏ j ∈ s,
      (((1-p j : ℝ) : ℂ)+(p j : ℂ)*fourier 1 t)) * fourier (-(n : ℤ)) t =
        ∑ k ∈ Finset.range (d+n+1), (m (k : ℤ) : ℂ)*fourier ((k : ℤ)-n) t := by
    have he := congrArg (Polynomial.eval₂ Complex.ofRealHom (fourier 1 t))
      (bernoulliCountPolynomial_expand s hp)
    have hprod : (bernoulliCountPolynomial s p).eval₂ Complex.ofRealHom (fourier 1 t) =
        ∏ j ∈ s, (((1-p j : ℝ) : ℂ)+(p j : ℂ)*fourier 1 t) := by
      unfold bernoulliCountPolynomial
      rw [← coe_eval₂RingHom, map_prod]
      simp only [coe_eval₂RingHom, eval₂_add, eval₂_C, eval₂_mul, eval₂_X]
      rfl
    change _ = _ at he
    rw [hprod, eval₂_finsetSum] at he
    rw [he, Finset.sum_mul, show s.card = d+n by simp [s]]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eval₂_monomial, angularMonomial_pow, mul_assoc, ← fourier_add, sub_eq_add_neg]
    rfl
  have hi (k : ℕ) : Integrable (fun t : Angle ↦ (m (k : ℤ) : ℂ)*fourier ((k : ℤ)-n) t)
      AddCircle.haarAddCircle :=
    (continuous_const.mul (fourier _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc (k : ℕ) : (k : ℤ)-n = 0 ↔ k = n := by
    rw [sub_eq_zero]
    exact_mod_cast (Iff.rfl : k = n ↔ k = n)
  unfold geometricBernoulliCount
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  change (∫ t : Angle, (∏ j ∈ s,
    (((1-p j : ℝ) : ℂ)+(p j : ℂ)*fourier 1 t)) * fourier (-(n : ℤ)) t
    ∂AddCircle.haarAddCircle) = (m (n : ℤ) : ℂ)
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun k _ ↦ hi k)]
  simp_rw [integral_const_mul, integral_angularMonomial, hc, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (by omega))]
  · simp
  · intro k _ hk
    simp [hk]

/-- The atomic count normalization in the contour bound has a variance
lower bound at the calibrated multiplicity. -/
theorem geometricBernoulliCount_zero_norm_lower {a q : ℝ} (ha : 0 < a) (hq : 0 < q)
    {d n R : ℕ} (hd : 0 < d) (hn : 0 < n) (hR : 0 < R)
    (hmean : ∑ j ∈ Finset.range (d+n), geometricProbability a q j = (n : ℝ))
    (hvar : ∑ j ∈ Finset.range (d+n),
      geometricProbability a q j*(1-geometricProbability a q j) ≤ (R : ℝ)^2/2) :
    1/(2*(2*(R : ℝ)+1)) ≤ ‖geometricBernoulliCount a q d n 0‖ := by
  rw [geometricBernoulliCount_zero_eq_countMass ha hq, Complex.norm_real]
  have hp (j : ℕ) (_ : j ∈ Finset.range (d+n)) : geometricProbability a q j ∈ Set.Ioo (0 : ℝ) 1 := by
    have hw : 0 < a*q^j := mul_pos ha (pow_pos hq _)
    exact ⟨div_pos hw (by positivity),
      (div_lt_one (by positivity : 0 < 1+a*q^j)).2 (by linarith)⟩
  rw [Real.norm_of_nonneg (bernoulliCountMass_nonneg _ hp _)]
  exact bernoulliCountMass_integerMean_lower _ hp hn
    (by rw [Finset.card_range]; omega) hmean hR hvar

end Foulkes.FixedScale
