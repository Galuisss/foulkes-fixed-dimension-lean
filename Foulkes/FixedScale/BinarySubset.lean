import Foulkes.FixedScale.BinaryQBinomial
import Foulkes.FixedScale.BinaryLocalization

open Filter Topology MeasureTheory Foulkes.Finite

namespace Foulkes.FixedScale

local instance : Fact (0 < (2 : ℝ) * Real.pi) :=
  ⟨mul_pos (by norm_num) Real.pi_pos⟩

noncomputable def geometricSubsetWeight (q : ℂ) (N n : ℕ) : ℂ :=
  ∑ s ∈ Finset.powersetCard n (Finset.range N), ∏ j ∈ s, q^j

def triangularSize (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, j

theorem triangularSize_succ (n : ℕ) : triangularSize (n+1) = triangularSize n + n :=
  Finset.sum_range_succ _ _

theorem geometricSubsetWeight_succ_succ (q : ℂ) (N n : ℕ) :
    geometricSubsetWeight q (N+1) (n+1) =
      geometricSubsetWeight q N (n+1) + q^N * geometricSubsetWeight q N n := by
  classical
  unfold geometricSubsetWeight
  rw [Finset.range_add_one, Finset.powersetCard_succ_insert (by simp : N ∉ Finset.range N) n]
  have hdis : Disjoint (Finset.powersetCard (n+1) (Finset.range N))
      ((Finset.powersetCard n (Finset.range N)).image (insert N)) := by
    apply Finset.disjoint_left.2
    intro s hs he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
    have hsub := (Finset.mem_powersetCard.mp hs).1
    exact (Finset.notMem_range_self) (hsub (Finset.mem_insert_self _ _))
  rw [Finset.sum_union hdis, Finset.sum_image]
  · rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s hs
    have h : N ∉ s := fun h ↦ Finset.notMem_range_self ((Finset.mem_powersetCard.mp hs).1 h)
    rw [Finset.prod_insert h]
  · intro s hs t ht he
    have hsN : N ∉ s := fun h ↦ Finset.notMem_range_self ((Finset.mem_powersetCard.mp hs).1 h)
    have htN : N ∉ t := fun h ↦ Finset.notMem_range_self ((Finset.mem_powersetCard.mp ht).1 h)
    have h := congrArg (fun s : Finset ℕ ↦ s.erase N) he
    simpa [Finset.erase_insert, hsN, htN] using h

/-- The binary complete coefficient is the fixed-cardinality sum of
distinct geometric sites after the staircase shift. -/
theorem geometricSubsetWeight_eq_geometricComplete (q : ℂ) (d n : ℕ) :
    geometricSubsetWeight q (d+n) n = q^(triangularSize n) * geometricComplete q d n := by
  induction d generalizing n with
  | zero =>
    unfold geometricSubsetWeight triangularSize
    have he : (Finset.range n).powersetCard n = {Finset.range n} := by
      simpa using Finset.powersetCard_self (Finset.range n)
    rw [zero_add, he, Finset.sum_singleton, Finset.prod_pow_eq_pow_sum]
    simp [geometricComplete, completeWeight, completeSeries, coeff_weightGeom]
  | succ d hd =>
    induction n with
    | zero => simp [geometricSubsetWeight, geometricComplete, triangularSize]
    | succ n hn =>
      rw [show d+1+(n+1)=(d+n+1)+1 by omega, geometricSubsetWeight_succ_succ,
        show d+n+1=d+(n+1) by omega]
      rw [hd (n+1), show d+(n+1)=d+1+n by omega, hn, geometricComplete_succ_succ]
      rw [mul_add, triangularSize_succ, pow_add q (triangularSize n) n,
        show d+1+n=(d+1)+n by rfl, pow_add q (d+1) n]
      ring

/-- The count Fourier projection of the product over Bernoulli sites. -/
theorem binary_site_product_count_integral {N n : ℕ} (w : ℕ → ℂ) :
    (∫ t : Angle, (∏ j ∈ Finset.range N, (1 + w j * fourier 1 t)) * fourier (-(n : ℤ)) t
      ∂AddCircle.haarAddCircle) =
      ∑ s ∈ Finset.powersetCard n (Finset.range N), ∏ j ∈ s, w j := by
  classical
  let S := (Finset.range N).powerset
  let M (s : Finset ℕ) : ℂ := ∏ j ∈ s, w j
  have he (t : Angle) :
      (∏ j ∈ Finset.range N, (1 + w j * fourier 1 t)) * fourier (-(n : ℤ)) t =
        ∑ s ∈ S, M s * fourier ((s.card : ℤ) - n) t := by
    simp_rw [add_comm (1 : ℂ)]
    rw [Finset.prod_add, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
      angularMonomial_pow, mul_assoc, ← fourier_add]
    rfl
  have hi (s : Finset ℕ) : Integrable (fun t : Angle ↦ M s * fourier ((s.card : ℤ) - n) t)
      AddCircle.haarAddCircle :=
    (continuous_const.mul (fourier _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hk (s : Finset ℕ) : (s.card : ℤ) - n = 0 ↔ s.card = n := by
    rw [sub_eq_zero]
    exact_mod_cast (Iff.rfl : s.card = n ↔ s.card = n)
  simp_rw [he]
  rw [integral_finsetSum _ (fun s _ ↦ hi s)]
  simp_rw [integral_const_mul, integral_angularMonomial, hk, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, Finset.powersetCard_eq_filter, S, M]

theorem binary_geometric_site_count_integral (a q : ℂ) (d n : ℕ) :
    (∫ t : Angle, (∏ j ∈ Finset.range (d+n), (1 + a * q^j * fourier 1 t)) * fourier (-(n : ℤ)) t
      ∂AddCircle.haarAddCircle) =
      a^n * q^(triangularSize n) * geometricComplete q d n := by
  rw [binary_site_product_count_integral (fun j ↦ a*q^j), mul_assoc,
    ← geometricSubsetWeight_eq_geometricComplete]
  unfold geometricSubsetWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hs).2]

noncomputable def geometricProbability (a q : ℝ) (j : ℕ) : ℝ :=
  a * q^j / (1 + a * q^j)

theorem geometricProbability_bounds {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q) (j : ℕ) :
    0 ≤ geometricProbability a q j ∧ geometricProbability a q j ≤ 1 := by
  have hw : 0 ≤ a * q^j := mul_nonneg ha (pow_nonneg hq j)
  exact ⟨div_nonneg hw (by positivity),
    (div_le_one (by positivity : 0 < 1+a*q^j)).2 (by linarith)⟩

noncomputable def geometricBernoulliCount (a q : ℝ) (d n : ℕ) (θ : ℝ) : ℂ :=
  ∫ t : Angle, (∏ j ∈ Finset.range (d+n),
    (((1-geometricProbability a q j : ℝ) : ℂ) +
      (geometricProbability a q j : ℂ) * fourier 1 t * Complex.exp (((j : ℝ)*θ : ℝ) * Complex.I))) *
    fourier (-(n : ℤ)) t ∂AddCircle.haarAddCircle

private theorem fourier_one_angle (t : ℝ) :
    fourier 1 (t : Angle) = Complex.exp ((t : ℂ)*Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- Count Fourier inversion of the tilted Bernoulli law gives the genuine
geometric complete coefficient on its complex contour. -/
theorem geometricBernoulliCount_mul_normalizer {a q : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q)
    (d n : ℕ) (θ : ℝ) :
    (∏ j ∈ Finset.range (d+n), (1+(a : ℂ)*(q : ℂ)^j)) *
      geometricBernoulliCount a q d n θ =
    (a : ℂ)^n * ((q : ℂ) * Complex.exp ((θ : ℂ)*Complex.I))^(triangularSize n) *
      geometricComplete ((q : ℂ) * Complex.exp ((θ : ℂ)*Complex.I)) d n := by
  rw [geometricBernoulliCount, ← integral_const_mul, ← binary_geometric_site_count_integral]
  congr 1
  funext t
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  unfold geometricProbability
  have hw : 0 ≤ a * q^j := mul_nonneg ha (pow_nonneg hq j)
  have hden : (1 : ℂ) + (a : ℂ)*(q : ℂ)^j ≠ 0 := by
    exact_mod_cast (show (1 : ℝ) + a*q^j ≠ 0 by positivity)
  push_cast
  rw [mul_pow, ← Complex.exp_nat_mul]
  field_simp
  ring

/-- The consecutive probability block bounds the Fourier count numerator
uniformly in the count phase. -/
theorem geometricBernoulliCount_norm_le {a q η θ : ℝ} (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hθ : |θ| ≤ Real.pi) {d n off L : ℕ}
    (hN : off+L ≤ d+n) (hL : 2 ≤ L)
    (hblock : ∀ j ∈ Finset.Ico off (off+L),
      η ≤ geometricProbability a q j ∧ geometricProbability a q j ≤ 1-η) :
    ‖geometricBernoulliCount a q d n θ‖ ≤
      Real.exp (-(η*(1-η) * ((1 / (36 * Real.pi^2)) * L *
        (min 1 ((L : ℝ)*|θ|))^2))) := by
  unfold geometricBernoulliCount
  let C := Real.exp (-(η*(1-η) * ((1 / (36 * Real.pi^2)) * L *
    (min 1 ((L : ℝ)*|θ|))^2)))
  refine (norm_integral_le_of_norm_le_const (C := C) <| Eventually.of_forall ?_).trans ?_
  · intro t
    obtain ⟨u, rfl⟩ : ∃ u : ℝ, (u : Angle) = t := QuotientAddGroup.mk_surjective t
    have hnorm : ‖fourier (-(n : ℤ)) (u : Angle)‖ = 1 := by
      rw [fourier_apply, Circle.norm_coe]
    rw [norm_mul, hnorm, mul_one]
    have h (j : ℕ) : ((((1-geometricProbability a q j : ℝ) : ℂ) +
        (geometricProbability a q j : ℂ) * fourier 1 (u : Angle) *
          Complex.exp (((j : ℝ)*θ : ℝ) * Complex.I))) =
        bernoulliPhase (geometricProbability a q j) (u + (j : ℝ)*θ) := by
      rw [fourier_one_angle, bernoulliPhase]
      push_cast
      rw [add_mul, Complex.exp_add, mul_assoc]
    simp_rw [h]
    exact bernoulliProduct_norm_le_of_consecutive_block hN hL hη hη₁ hθ u
      (fun j _ ↦ geometricProbability_bounds ha hq j) hblock
  · simp [C]

/-- The exact binary complete coefficient inherits the exponential block
bound, with the mean-count mass as its normalization factor. -/
theorem geometricComplete_norm_mul_count_le {a q η θ : ℝ} (ha : 0 < a) (hq : 0 < q)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hθ : |θ| ≤ Real.pi) {d n off L : ℕ}
    (hN : off+L ≤ d+n) (hL : 2 ≤ L)
    (hblock : ∀ j ∈ Finset.Ico off (off+L),
      η ≤ geometricProbability a q j ∧ geometricProbability a q j ≤ 1-η) :
    ‖geometricComplete ((q : ℂ)*Complex.exp ((θ : ℂ)*Complex.I)) d n‖ *
      ‖geometricBernoulliCount a q d n 0‖ ≤ ‖geometricComplete (q : ℂ) d n‖ *
      Real.exp (-(η*(1-η) * ((1 / (36 * Real.pi^2)) * L *
        (min 1 ((L : ℝ)*|θ|))^2))) := by
  let Z := ‖∏ j ∈ Finset.range (d+n), (1+(a : ℂ)*(q : ℂ)^j)‖
  let S := a^n*q^(triangularSize n)
  have hnorm (u : ℝ) : Z * ‖geometricBernoulliCount a q d n u‖ =
      S * ‖geometricComplete ((q : ℂ)*Complex.exp ((u : ℂ)*Complex.I)) d n‖ := by
    have h := congrArg norm (geometricBernoulliCount_mul_normalizer ha.le hq.le d n u)
    simpa only [Z, S, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hq.le] using h
  have h₀ := hnorm 0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h₀
  have hB := geometricBernoulliCount_norm_le ha.le hq.le hη hη₁ hθ hN hL hblock
  have hS : 0 < S := by dsimp [S]; positivity
  apply le_of_mul_le_mul_left _ hS
  calc
    _ = (Z * ‖geometricBernoulliCount a q d n θ‖) *
        ‖geometricBernoulliCount a q d n 0‖ := by rw [hnorm]; ring
    _ = S * ‖geometricComplete (q : ℂ) d n‖ * ‖geometricBernoulliCount a q d n θ‖ := by
      rw [← h₀]
      ring
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hB (mul_nonneg hS.le (norm_nonneg _))

end Foulkes.FixedScale
