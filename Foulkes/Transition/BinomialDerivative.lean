import Foulkes.Transition.CountDerivative
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Analysis.SpecialFunctions.Pochhammer

namespace Foulkes.FixedScale.CountCurve

open Finset Polynomial
open scoped BigOperators Classical
noncomputable section

theorem ringChoose_eq_product (t : ℝ) (n : ℕ) :
    Ring.choose t n = (∏ i ∈ range n, (t-i))/n.factorial := by
  have he (k : ℕ) : (descPochhammer ℤ k).smeval t = ∏ i ∈ range k, (t-i) := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [descPochhammer_succ_right,Polynomial.smeval_mul,prod_range_succ,ih]
        simp [Polynomial.smeval_natCast]
  rw [Ring.choose_eq_smul,he,smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- Differentiating a binomial coefficient at zero inserts the
corresponding coefficient of the formal logarithm. -/
theorem hasDerivAt_ringChoose_zero (n : ℕ) :
    HasDerivAt (fun t : ℝ => Ring.choose t n) (PowerSeries.coeff n (PowerSeries.log ℝ)) 0 := by
  cases n with
  | zero => simpa using hasDerivAt_const (0:ℝ) (1:ℝ)
  | succ n =>
      let P (t : ℝ) := ∏ i ∈ range n, (t-(i+1:ℕ))
      have hP : DifferentiableAt ℝ P 0 := by
        unfold P
        fun_prop
      have hfun : (fun t : ℝ => Ring.choose t (n+1)) =
          fun t => (t*P t)/((n+1).factorial:ℝ) := by
        funext t
        rw [ringChoose_eq_product,prod_range_succ',Nat.cast_zero,sub_zero,mul_comm]
      have hzero : P 0 = (-1:ℝ)^n*n.factorial := by
        simp only [P,zero_sub,Finset.prod_neg,card_range,← Nat.cast_prod,
          ← Nat.factorial_eq_prod_range_add_one]
      rw [hfun]
      have h := ((hasDerivAt_id (0:ℝ)).mul hP.hasDerivAt).div_const ((n+1).factorial:ℝ)
      have hp : PowerSeries.coeff (n+1) (PowerSeries.log ℝ) = (-1:ℝ)^n/(n+1) := by
        rw [PowerSeries.coeff_log, ite_eq_right (Nat.succ_ne_zero n)]
        push_cast
        rw [show n+1+1=n+2 by omega,pow_add]
        norm_num
      rw [hp]
      convert h using 1
      · rfl
      · simp only [id_eq,one_mul,zero_mul,add_zero,hzero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
        rw [mul_comm ((n:ℝ)+1),mul_comm ((-1:ℝ)^n),
          mul_div_mul_left _ _ (by positivity : (n.factorial:ℝ) ≠ 0)]

/-- The formal logarithmic insertion for every count coefficient of
the fractional Euler factor. -/
theorem hasDerivAt_ringChoose (t : ℝ) (n : ℕ) :
    HasDerivAt (fun u : ℝ => Ring.choose u n)
      (PowerSeries.coeff n (PowerSeries.binomialSeries ℝ t * PowerSeries.log ℝ)) t := by
  have hfun : (fun u : ℝ => Ring.choose (t+u) n) =
      fun u => ∑ ij ∈ antidiagonal n, Ring.choose t ij.1 * Ring.choose u ij.2 :=
    funext fun u => Ring.add_choose_eq n (Commute.all _ _)
  have h : HasDerivAt (fun u : ℝ => Ring.choose (t+u) n)
      (PowerSeries.coeff n (PowerSeries.binomialSeries ℝ t * PowerSeries.log ℝ)) 0 := by
    rw [hfun,PowerSeries.coeff_mul]
    simp only [PowerSeries.binomialSeries_coeff,smul_eq_mul,mul_one]
    apply HasDerivAt.fun_sum
    intro ij _
    exact (hasDerivAt_ringChoose_zero ij.2).const_mul _
  have hs : HasDerivAt (fun u : ℝ => u-t) 1 t := (hasDerivAt_id t).sub_const t
  have h' : HasDerivAt (fun u : ℝ => Ring.choose (t+u) n)
      (PowerSeries.coeff n (PowerSeries.binomialSeries ℝ t * PowerSeries.log ℝ))
      ((fun u : ℝ => u-t) t) := by simpa only [sub_self] using h
  have he : (fun u : ℝ => Ring.choose (t+u) n) ∘ (fun u : ℝ => u-t) =
      (fun u : ℝ => Ring.choose u n) := by
    funext u
    rw [Function.comp_apply,show t+(u-t)=u by ring]
  simpa only [he,mul_one] using h'.comp (h:=fun u : ℝ => u-t) t hs

/-- The polynomial used by the actual count curve is the finite sum
of the binomial coefficients whose derivatives insert the logarithm. -/
theorem fractional_eq_sum_ringChoose {A : Type*} [CommRing A] [Algebra ℝ A]
    (P : A) (N : ℕ) (t : ℝ) :
    fractional P N t =
      ∑ k ∈ range (N+2), algebraMap ℝ A (Ring.choose t k)*(P-1)^k := by
  unfold fractional
  conv_rhs => rw [sum_range_succ',sum_range_succ']
  norm_num only [Nat.zero_add,Ring.choose_zero_right,Ring.choose_one_right,map_one,pow_zero,pow_one,one_mul]
  simp_rw [show ∀ k : ℕ, k+1+1=k+2 from fun _ => rfl,ringChoose_eq_product t (_+2)]
  ac_rfl

private theorem finite_coeff_subst {A : Type*} [CommRing A] [Algebra ℝ A]
    (P : PowerSeries A) (h0 : P.constantCoeff = 0) (F : PowerSeries ℝ)
    {j N : ℕ} (hN : j < N) :
    PowerSeries.coeff j (F.subst P) =
      ∑ i ∈ range N, PowerSeries.coeff i F • PowerSeries.coeff j (P^i) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' h0)]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  apply mem_range.mpr
  by_contra! he
  have hi' : (j:ℕ∞) < i := by exact_mod_cast hN.trans_le he
  apply hi
  change PowerSeries.coeff i F • PowerSeries.coeff j (P^i) = 0
  rw [PowerSeries.coeff_of_lt_order _
    (hi'.trans_le (PowerSeries.le_order_pow_of_constantCoeff_eq_zero i h0)),smul_zero]

/-- The actual fractional product and the substituted binomial series
have identical retained count coefficients. -/
theorem coeff_fractional_eq_subst {A : Type*} [CommRing A] [Algebra ℝ A]
    (P : PowerSeries A) (h0 : P.constantCoeff=1) (t : ℝ) {j N : ℕ} (hN : j ≤ N+1) :
    PowerSeries.coeff j (fractional P N t) =
      PowerSeries.coeff j ((PowerSeries.binomialSeries ℝ t).subst (P-1)) := by
  have hP : (P-1).constantCoeff = 0 := by simp [h0]
  rw [fractional_eq_sum_ringChoose,finite_coeff_subst _ hP _ (by omega : j < N+2),map_sum]
  simp only [PowerSeries.binomialSeries_coeff,smul_eq_mul,mul_one]
  apply sum_congr rfl
  intro k _
  rw [← Algebra.smul_def,PowerSeries.coeff_smul]

/-- Under any real linear extraction, differentiation of the finite
fractional count coefficient inserts the formal logarithm. -/
theorem hasDerivAt_fractional_coeff {A : Type*} [CommRing A] [Algebra ℝ A]
    (P : PowerSeries A) (h0 : P.constantCoeff=1) (L : A →ₗ[ℝ] ℝ) (t : ℝ)
    {j N : ℕ} (hN : j ≤ N+1) :
    HasDerivAt (fun u => L (PowerSeries.coeff j (fractional P N u)))
      (L (PowerSeries.coeff j
        (((PowerSeries.binomialSeries ℝ t)*PowerSeries.log ℝ).subst (P-1)))) t := by
  have hP : (P-1).constantCoeff = 0 := by simp [h0]
  simp_rw [coeff_fractional_eq_subst P h0 _ hN,finite_coeff_subst _ hP _ (by omega : j < N+2),
    map_sum,map_smul,smul_eq_mul]
  simp only [PowerSeries.binomialSeries_coeff,smul_eq_mul,mul_one]
  apply HasDerivAt.fun_sum
  intro k _
  exact (hasDerivAt_ringChoose t k).mul_const _

private theorem coeff_subst_mul {A : Type*} [CommRing A] [Algebra ℝ A]
    (P Q : PowerSeries A) (hP : P.constantCoeff=0) (hQ : Q.constantCoeff=0)
    (F G : PowerSeries ℝ) {j N : ℕ} (hj : j < N) :
    PowerSeries.coeff j (F.subst P * G.subst Q) =
      ∑ u ∈ range N, ∑ v ∈ range N, (PowerSeries.coeff u F * PowerSeries.coeff v G) •
        PowerSeries.coeff j (P^u*Q^v) := by
  let A₀ : PowerSeries A := ∑ u ∈ range N, PowerSeries.coeff u F • P^u
  let A₁ : PowerSeries A := ∑ v ∈ range N, PowerSeries.coeff v G • Q^v
  have h₀ (k : ℕ) (hk : k ≤ j) : PowerSeries.coeff k (F.subst P) = PowerSeries.coeff k A₀ := by
    rw [finite_coeff_subst _ hP _ (hk.trans_lt hj)]
    simp only [A₀,map_sum,PowerSeries.coeff_smul]
  have h₁ (k : ℕ) (hk : k ≤ j) : PowerSeries.coeff k (G.subst Q) = PowerSeries.coeff k A₁ := by
    rw [finite_coeff_subst _ hQ _ (hk.trans_lt hj)]
    simp only [A₁,map_sum,PowerSeries.coeff_smul]
  calc
    _ = PowerSeries.coeff j (A₀*A₁) := by
      rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
      apply sum_congr rfl
      intro k hk
      rw [h₀ _ (HasAntidiagonal.antidiagonal.fst_le hk),h₁ _ (HasAntidiagonal.antidiagonal.snd_le hk)]
    _ = _ := by
      simp only [A₀,A₁,sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,PowerSeries.coeff_smul,
        smul_sum,smul_smul]
      rw [sum_comm]
      simp only [mul_comm]

/-- The exact derivative of the mixed positive-color factor in the
count curve, after any real linear extraction of its count coefficient. -/
theorem hasDerivAt_fractionalPair_coeff {A : Type*} [CommRing A] [Algebra ℝ A]
    (P Q : PowerSeries A) (hP : P.constantCoeff=1) (hQ : Q.constantCoeff=1)
    (L : A →ₗ[ℝ] ℝ) (t : ℝ) {j N : ℕ} (hN : j ≤ N+1) :
    let A₀ := (PowerSeries.binomialSeries ℝ (1-t)).subst (P-1)
    let A₁ := (PowerSeries.binomialSeries ℝ t).subst (Q-1)
    let log₀ := (PowerSeries.log ℝ).subst (P-1)
    let log₁ := (PowerSeries.log ℝ).subst (Q-1)
    HasDerivAt (fun u => L (PowerSeries.coeff j (fractional P N (1-u)*fractional Q N u)))
      (L (PowerSeries.coeff j ((A₀*A₁)*(log₁-log₀)))) t := by
  dsimp only
  let p := P-1
  let q := Q-1
  have hp : p.constantCoeff = 0 := by simp [p,hP]
  have hq : q.constantCoeff = 0 := by simp [q,hQ]
  have hS₀ := PowerSeries.HasSubst.of_constantCoeff_zero' hp
  have hS₁ := PowerSeries.HasSubst.of_constantCoeff_zero' hq
  let B₀ := PowerSeries.binomialSeries ℝ (1-t)
  let B₁ := PowerSeries.binomialSeries ℝ t
  let F (u : ℝ) := PowerSeries.binomialSeries ℝ (1-u)
  let G (u : ℝ) := PowerSeries.binomialSeries ℝ u
  let V := PowerSeries.log ℝ
  have hfun (u : ℝ) :
      PowerSeries.coeff j (fractional P N (1-u)*fractional Q N u) =
        PowerSeries.coeff j ((F u).subst p * (G u).subst q) := by
    rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
    apply sum_congr rfl
    intro k hk
    rw [coeff_fractional_eq_subst P hP _ ((HasAntidiagonal.antidiagonal.fst_le hk).trans hN),
      coeff_fractional_eq_subst Q hQ _ ((HasAntidiagonal.antidiagonal.snd_le hk).trans hN)]
  change HasDerivAt (fun u => L (PowerSeries.coeff j (fractional P N (1-u)*fractional Q N u)))
    (L (PowerSeries.coeff j ((B₀.subst p*B₁.subst q)*(V.subst q-V.subst p)))) t
  have hD₁ : (B₀.subst p*B₁.subst q)*V.subst q = B₀.subst p*(B₁*V).subst q := by
    rw [mul_assoc,PowerSeries.subst_mul hS₁]
  have hD₀ : (B₀.subst p*B₁.subst q)*V.subst p = (B₀*V).subst p*B₁.subst q := by
    rw [PowerSeries.subst_mul hS₀,mul_right_comm]
  simp_rw [hfun,mul_sub,hD₁,hD₀,map_sub,coeff_subst_mul p q hp hq _ _ (by omega : j < N+2),
    map_sum,map_smul,smul_eq_mul,← sum_sub_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro k _
  have h₀ : HasDerivAt (fun u => Ring.choose (1-u) i)
      (-(PowerSeries.coeff i (B₀*V))) t := by
    have hparam : HasDerivAt (fun u : ℝ => 1-u) (-1) t :=
      HasDerivAt.const_sub 1 (hasDerivAt_id t)
    have H := (hasDerivAt_ringChoose (1-t) i).comp (h:=fun u : ℝ => 1-u) t hparam
    change HasDerivAt ((fun u : ℝ => Ring.choose u i) ∘ (fun u : ℝ => 1-u)) _ t
    simpa only [B₀,V,mul_neg,mul_one] using H
  have H := (h₀.mul (hasDerivAt_ringChoose t k)).mul_const (L (PowerSeries.coeff j (p^i*q^k)))
  simp only [F,G,PowerSeries.binomialSeries_coeff,smul_eq_mul,mul_one]
  change HasDerivAt ((fun u => Ring.choose (1-u) i * Ring.choose u k) *
    (fun _ => L (PowerSeries.coeff j (p^i*q^k)))) _ t
  convert H using 1
  simp only [B₀,B₁,PowerSeries.binomialSeries_coeff,smul_eq_mul,mul_one]
  ring

end
end Foulkes.FixedScale.CountCurve
