import Foulkes.FixedScale.Parts
import Mathlib.RingTheory.PowerSeries.Trunc

namespace Foulkes.FixedScale.Parts

open scoped BigOperators Classical
open Finset MvPolynomial Foulkes.Finite

noncomputable section

variable {σ : Type*}

/-- Every nonzero coefficient has grade at least `k`. -/
def MinGrade (grade : (σ →₀ ℕ) →+ ℕ) (k : ℕ) (f : MvPolynomial σ ℤ) : Prop :=
  ∀ ⦃e⦄, grade e < k → f.coeff e = 0

theorem MinGrade.zero (grade : (σ →₀ ℕ) →+ ℕ) (k : ℕ) : MinGrade grade k 0 := by
  intro e _; simp

theorem MinGrade.of_zero (grade : (σ →₀ ℕ) →+ ℕ) (f : MvPolynomial σ ℤ) : MinGrade grade 0 f := by
  intro e h; omega

theorem MinGrade.monomial (grade : (σ →₀ ℕ) →+ ℕ) (e : σ →₀ ℕ) (c : ℤ) :
    MinGrade grade (grade e) (monomial e c) := by
  intro d hd
  exact (coeff_monomial _ _ _).trans (ite_eq_right (fun he => hd.ne (congrArg grade he).symm))

theorem MinGrade.of_le {grade : (σ →₀ ℕ) →+ ℕ} {k l : ℕ} {f : MvPolynomial σ ℤ}
    (hf : MinGrade grade l f) (hle : k ≤ l) : MinGrade grade k f :=
  fun _ h => hf (h.trans_le hle)

theorem MinGrade.mul {grade : (σ →₀ ℕ) →+ ℕ} {k l : ℕ} {f g : MvPolynomial σ ℤ}
    (hf : MinGrade grade k f) (hg : MinGrade grade l g) : MinGrade grade (k + l) (f * g) := by
  classical
  intro e he
  rw [coeff_mul]
  apply sum_eq_zero
  intro v hv
  have hsum := congrArg grade (mem_antidiagonal.1 hv)
  rw [map_add] at hsum
  by_cases h : grade v.1 < k
  · rw [hf h, zero_mul]
  · rw [hg (by omega), mul_zero]

theorem MinGrade.sum {ι : Type*} {grade : (σ →₀ ℕ) →+ ℕ} {k : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, MinGrade grade k (f i)) :
    MinGrade grade k (∑ i ∈ s, f i) := by
  intro e he
  rw [coeff_sum]
  exact sum_eq_zero (fun i hi => hf i hi he)

theorem MinGrade.prod {ι : Type*} {grade : (σ →₀ ℕ) →+ ℕ} (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) (k : ι → ℕ) (hf : ∀ i ∈ s, MinGrade grade (k i) (f i)) :
    MinGrade grade (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [sum_empty,prod_empty]; exact MinGrade.of_zero _ _
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact (hf i (mem_insert_self _ _)).mul (ih (fun j hj => hf j (mem_insert_of_mem hj)))

theorem MinGrade.pow {grade : (σ →₀ ℕ) →+ ℕ} {k : ℕ} {f : MvPolynomial σ ℤ}
    (hf : MinGrade grade k f) (n : ℕ) : MinGrade grade (k * n) (f ^ n) := by
  induction n with
  | zero => simp only [Nat.mul_zero, pow_zero]; exact MinGrade.of_zero _ _
  | succ n ih => rw [Nat.mul_succ, pow_succ]; exact ih.mul hf

/-- Agreement of the coefficients through a bound in an additive grading. -/
def AgreeThrough (grade : (σ →₀ ℕ) →+ ℕ) (N : ℕ) (f g : MvPolynomial σ ℤ) : Prop :=
  ∀ ⦃e⦄, grade e ≤ N → f.coeff e = g.coeff e

theorem AgreeThrough.trans {grade : (σ →₀ ℕ) →+ ℕ} {N : ℕ} {f g h : MvPolynomial σ ℤ}
    (hf : AgreeThrough grade N f g) (hg : AgreeThrough grade N g h) : AgreeThrough grade N f h :=
  fun _ he => (hf he).trans (hg he)

theorem AgreeThrough.symm {grade : (σ →₀ ℕ) →+ ℕ} {N : ℕ} {f g : MvPolynomial σ ℤ}
    (hf : AgreeThrough grade N f g) : AgreeThrough grade N g f := fun _ he => (hf he).symm

theorem AgreeThrough.mono {grade : (σ →₀ ℕ) →+ ℕ} {N M : ℕ} {f g : MvPolynomial σ ℤ}
    (hf : AgreeThrough grade M f g) (hNM : N ≤ M) : AgreeThrough grade N f g :=
  fun _ he => hf (he.trans hNM)

theorem AgreeThrough.mul {grade : (σ →₀ ℕ) →+ ℕ} {N : ℕ} {f f' g g' : MvPolynomial σ ℤ}
    (hf : AgreeThrough grade N f f') (hg : AgreeThrough grade N g g') :
    AgreeThrough grade N (f * g) (f' * g') := by
  classical
  intro e he
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro v hv
  have hs := congrArg grade (mem_antidiagonal.1 hv)
  rw [map_add] at hs
  rw [hf (by omega), hg (by omega)]

theorem AgreeThrough.mul_with_minGrade {grade : (σ →₀ ℕ) →+ ℕ} {N k : ℕ} {f f' g : MvPolynomial σ ℤ}
    (hf : AgreeThrough grade N f f') (hg : MinGrade grade k g) :
    AgreeThrough grade (N + k) (f * g) (f' * g) := by
  classical
  intro e he
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro v hv
  have hs := congrArg grade (mem_antidiagonal.1 hv)
  rw [map_add] at hs
  by_cases h : grade v.1 ≤ N
  · rw [hf h]
  · rw [hg (by omega), mul_zero, mul_zero]

theorem AgreeThrough.prod {ι : Type*} {grade : (σ →₀ ℕ) →+ ℕ} {N : ℕ} (s : Finset ι)
    (f g : ι → MvPolynomial σ ℤ) (h : ∀ i ∈ s, AgreeThrough grade N (f i) (g i)) :
    AgreeThrough grade N (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [prod_empty]; intro _ _; rfl
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- Finite geometric sum in the spatial polynomial ring. -/
def geomPrefix (N : ℕ) (u : MvPolynomial σ ℤ) : MvPolynomial σ ℤ := ∑ j ∈ range (N + 1), u ^ j

theorem geomPrefix_cancel {grade : (σ →₀ ℕ) →+ ℕ} (N : ℕ) (u : MvPolynomial σ ℤ)
    (hu : MinGrade grade 1 u) : AgreeThrough grade N ((1 - u) * geomPrefix N u) 1 := by
  intro e he
  rw [mul_comm, geomPrefix, geom_sum_mul_neg, coeff_sub,
    (hu.pow (N + 1)) (by simpa only [one_mul] using Nat.lt_succ_of_le he), sub_zero]

theorem geomPrefix_agree_one {grade : (σ →₀ ℕ) →+ ℕ} (D N : ℕ) (u : MvPolynomial σ ℤ)
    (hu : MinGrade grade (D + 1) u) : AgreeThrough grade D (geomPrefix N u) 1 := by
  intro e he
  rw [geomPrefix, sum_range_succ', pow_zero]
  simp only [AddMonoidAlgebra.coeff_add]
  apply add_eq_right.2
  rw [coeff_sum]
  apply sum_eq_zero
  intro i _
  apply (hu.pow (i + 1))
  exact (Nat.lt_succ_of_le he).trans_le (Nat.le_mul_of_pos_right _ (by omega))

theorem geomPrefix_agree_count {grade : (σ →₀ ℕ) →+ ℕ} {D N M : ℕ} (u : MvPolynomial σ ℤ)
    (hu : MinGrade grade 1 u) (hN : D ≤ N) (hM : N ≤ M) :
    AgreeThrough grade D (geomPrefix N u) (geomPrefix M u) := by
  intro e he
  simp only [geomPrefix, coeff_sum]
  apply sum_subset (range_mono (by omega))
  intro k _ hk
  have he' : grade e < k := by
    have hn := not_lt.1 (fun h => hk (mem_range.2 h))
    omega
  exact (hu.pow k) (by simpa only [one_mul] using he')

/-- After expanding the geometric factors, retain all terms of count at most `N`. -/
def completePrefix {A : Type*} [Fintype A] (N : ℕ) (u : A → MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  ∑ j ∈ range (N + 1), completeWeight u j

/-- For positive-grade letters, dropping the total count cap changes only
coefficients of grade greater than the cap. -/
theorem completePrefix_agree_geomProduct {A : Type*} [Fintype A] (u : A → MvPolynomial σ ℤ)
    (grade : (σ →₀ ℕ) →+ ℕ) (N : ℕ) (hu : ∀ i, MinGrade grade 1 (u i)) :
    AgreeThrough grade N (completePrefix N u) (∏ i, geomPrefix N (u i)) := by
  classical
  let f (i : A) := (weightGeom (u i)).trunc (N + 1)
  let p := ∏ i, f i
  let B := N * (Fintype.card A + 1) + 1
  have hfcoeff (i : A) (k : ℕ) : (f i).coeff k = if k < N + 1 then u i ^ k else 0 := by
    dsimp [f]
    rw [PowerSeries.coeff_trunc, coeff_weightGeom]
  have hpart (k : ℕ) : p.coeff k =
      ∑ m ∈ finsuppAntidiag (univ : Finset A) k, ∏ i, (f i).coeff (m i) := by
    have hpcoe : (p : PowerSeries (MvPolynomial σ ℤ)) =
        ∏ i : A, (↑(f i) : PowerSeries (MvPolynomial σ ℤ)) :=
      map_prod Polynomial.coeToPowerSeries.ringHom f univ
    rw [← Polynomial.coeff_coe, hpcoe, PowerSeries.coeff_prod]
    simp only [Polynomial.coeff_coe]
  have hre (k : ℕ) (hk : k < N + 1) : p.coeff k = completeWeight u k := by
    rw [hpart, completeWeight, completeSeries, PowerSeries.coeff_prod]
    apply sum_congr rfl
    intro m hm
    have hsum := (mem_finsuppAntidiag.1 hm).1
    apply prod_congr rfl
    intro i _
    have hmi := single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [show (∑ i, m i) = k from hsum] at hmi
    rw [hfcoeff, ite_eq_left (hmi.trans_lt hk), coeff_weightGeom]
  have hmin (k : ℕ) : MinGrade grade k (p.coeff k) := by
    rw [hpart]
    apply MinGrade.sum
    intro m hm
    rw [← (mem_finsuppAntidiag.1 hm).1]
    apply MinGrade.prod
    intro i _
    rw [hfcoeff]
    split_ifs
    · simpa only [one_mul] using (hu i).pow (m i)
    · exact MinGrade.zero _ _
  have hdeg : p.natDegree < B := by
    have hp : p.natDegree ≤ N * Fintype.card A := by
      calc
        _ ≤ ∑ i, (f i).natDegree := Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _i : A, N := sum_le_sum (fun i _ => Nat.lt_succ_iff.1 (PowerSeries.natDegree_trunc_lt _ N))
        _ = _ := by simp [Nat.mul_comm]
    exact hp.trans_lt (by simp [B, Nat.mul_add])
  have hprod : (∏ i, geomPrefix N (u i)) = p.eval 1 := by
    change (∏ i, geomPrefix N (u i)) = (∏ i, f i).eval 1
    rw [Polynomial.eval_prod]
    apply prod_congr rfl
    intro i _
    change geomPrefix N (u i) = (PowerSeries.trunc (N + 1) (weightGeom (u i))).eval₂ (RingHom.id _) 1
    rw [PowerSeries.eval₂_trunc_eq_sum_range]
    simp only [geomPrefix, coeff_weightGeom, RingHom.id_apply, one_pow, mul_one]
  intro e he
  rw [hprod, Polynomial.eval_eq_sum_range' hdeg, completePrefix, coeff_sum, coeff_sum]
  simp only [one_pow, mul_one]
  calc
    _ = ∑ k ∈ range (N + 1), (p.coeff k).coeff e := sum_congr rfl fun k hk =>
      congrArg (fun f : MvPolynomial σ ℤ => f.coeff e) (hre k (mem_range.1 hk)).symm
    _ = _ := by
      apply sum_subset (range_mono (by dsimp [B]; rw [Nat.mul_add]; simp))
      intro k _ hk
      have h := not_lt.1 (fun hh => hk (mem_range.2 hh))
      exact hmin k (he.trans_lt (by omega))

theorem completeWeight_of_distinguished_one {A : Type*} [Fintype A] (u : A → MvPolynomial σ ℤ)
    (a : A) [Fintype {i : A // i ≠ a}] (ha : u a = 1) (n : ℕ) :
    completeWeight u n = completePrefix n (fun i : {i // i ≠ a} => u i.val) := by
  classical
  rw [← completeWeight_equiv (Equiv.optionSubtypeNe a) u]
  unfold completeWeight completeSeries completePrefix
  rw [Fintype.prod_option]
  simp only [Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some, ha]
  rw [mul_comm, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_weightGeom, one_pow, mul_one, completeWeight, completeSeries]

end
end Foulkes.FixedScale.Parts
