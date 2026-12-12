import Foulkes.FixedScale.BinaryAnalytic

open MeasureTheory Foulkes.Finite MvPolynomial
open scoped Real

namespace Foulkes.FixedScale

local instance : Fact (0 < (2 : ℝ)*Real.pi) :=
  ⟨mul_pos (by norm_num) Real.pi_pos⟩

abbrev binarySecond {r : ℕ} : Fin (r+2) := (0 : Fin (r+1)).succ

noncomputable def binaryTailExponent {r : ℕ} (k : Fin (r+2) →₀ ℕ) : Fin r →₀ ℕ :=
  stripExponent (fun i ↦ k i.succ.succ)

theorem binaryTailSpecialize_coeff_eq_sum {r : ℕ}
    (x : Fin 2 → ℂ) (p : MvPolynomial (Fin (r+2)) ℤ) (tail : Fin r →₀ ℕ) :
    (binaryTailSpecialize x p).coeff tail =
      ∑ k ∈ p.support, if binaryTailExponent k = tail then
        (p.coeff k : ℂ)*x 0^(k 0)*x 1^(k binarySecond) else 0 := by
  classical
  unfold binaryTailSpecialize
  rw [coe_eval₂Hom, eval₂_eq', coeff_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [binaryTailPoint, binaryCoordinateJoin, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have he : (∏ i : Fin r, (X i : TailPolynomial r)^(k i.succ.succ)) =
      monomial (binaryTailExponent k) (1 : ℂ) := by
    rw [monomial_eq, map_one, one_mul, Finsupp.prod_pow]
    simp only [binaryTailExponent, stripExponent_apply]
  have hC : (Int.castRingHom (TailPolynomial r)) (p.coeff k) =
      C (p.coeff k : ℂ) := by simp
  rw [he, hC, ← map_pow, ← map_pow, ← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul,
    C_mul_monomial, coeff_monomial]
  simp

private theorem binary_tail_exponent_sum {r : ℕ} (k : Fin (r+2) →₀ ℕ) :
    k.degree = k 0 + k binarySecond + (binaryTailExponent k).degree := by
  simp only [Finsupp.degree_eq_sum, Fin.sum_univ_succ, binaryTailExponent,
    stripExponent_apply, add_assoc]

private theorem binary_fourier_coe (k : ℤ) (θ : ℝ) :
    fourier k (θ : Angle) = Complex.exp ((k : ℂ)*(θ : ℂ)*Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- Normalized Haar integration over the full period, written on the
symmetric real interval used by the binary contour. -/
theorem integral_haarAngle_eq_symmetric {f : Angle → ℂ} :
    (∫ t, f t ∂AddCircle.haarAddCircle) =
      ((2*Real.pi : ℝ)⁻¹ : ℝ) • ∫ θ in -Real.pi..Real.pi, f (θ : Angle) := by
  rw [AddCircle.integral_haarAddCircle]
  congr 1
  rw [← AddCircle.integral_preimage (2*Real.pi) (-Real.pi) f,
    intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)]
  rw [show -Real.pi+2*Real.pi = Real.pi by ring]

noncomputable def binaryVerticalPoint (β θ : ℝ) : ℂ :=
  (β : ℂ)+(θ : ℂ)*Complex.I

noncomputable def binaryHeadFrequency {r : ℕ} (k : Fin (r+2) →₀ ℕ) : ℝ :=
  ((k 0 : ℝ)-(k binarySecond : ℝ))/2

/-- A homogeneous multivariate coefficient, after the tail coefficient
is fixed, is given by a single binary contour integral. -/
theorem homogeneousCoeff_eq_binary_one_angle {r D : ℕ} {p : MvPolynomial (Fin (r+2)) ℤ}
    (hp : p.IsHomogeneous D) (k : Fin (r+2) →₀ ℕ) (hk : k.degree = D) (β : ℝ) :
    (p.coeff k : ℂ) =
      ((2*Real.pi : ℝ)⁻¹ : ℝ) • ∫ θ in -Real.pi..Real.pi,
        (binaryTailSpecialize (binaryHeadOnContour β θ) p).coeff (binaryTailExponent k) *
          Complex.exp (-(binaryHeadFrequency k : ℂ)*binaryVerticalPoint β θ) := by
  classical
  let S := p.support.filter (fun q ↦ binaryTailExponent q = binaryTailExponent k)
  let ν (q : Fin (r+2) →₀ ℕ) : ℤ := (q 0 : ℤ) - k 0
  let c (q : Fin (r+2) →₀ ℕ) : ℂ := (p.coeff q : ℂ) * Complex.exp ((ν q : ℂ)*(β : ℂ))
  let F (α : Angle) : ℂ := ∑ q ∈ S, c q * fourier (ν q) α
  have hsum {q : Fin (r+2) →₀ ℕ} (hq : q ∈ S) : q 0 + q binarySecond = k 0 + k binarySecond := by
    have hmem := Finset.mem_filter.mp hq
    have hq' : q.degree = D := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (MvPolynomial.mem_support_iff.mp hmem.1)
    rw [binary_tail_exponent_sum, hmem.2] at hq'
    rw [binary_tail_exponent_sum] at hk
    omega
  have he (θ : ℝ) :
      (binaryTailSpecialize (binaryHeadOnContour β θ) p).coeff (binaryTailExponent k) *
          Complex.exp (-(binaryHeadFrequency k : ℂ)*binaryVerticalPoint β θ) = F (θ : Angle) := by
    rw [binaryTailSpecialize_coeff_eq_sum, ← Finset.sum_filter, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q hq
    rw [binaryHeadOnContour_eq_exp]
    change (p.coeff q : ℂ)*Complex.exp (binaryVerticalPoint β θ/2)^(q 0)*
      Complex.exp (-(binaryVerticalPoint β θ)/2)^(q binarySecond) *
        Complex.exp (-(binaryHeadFrequency k : ℂ)*binaryVerticalPoint β θ) =
      c q * fourier (ν q) (θ : Angle)
    rw [binary_fourier_coe]
    dsimp only [c]
    simp only [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    have hsum' : (q 0 : ℂ) + (q binarySecond : ℂ) = (k 0 : ℂ)+(k binarySecond : ℂ) := by
      exact_mod_cast hsum hq
    simp only [ν, binaryVerticalPoint, binaryHeadFrequency]
    push_cast
    linear_combination -((β : ℂ)+(θ : ℂ)*Complex.I)/2 * hsum'
  have hint (q : Fin (r+2) →₀ ℕ) : Integrable (fun α : Angle ↦ c q * fourier (ν q) α)
      AddCircle.haarAddCircle :=
    (continuous_const.mul (fourier _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq (q : Fin (r+2) →₀ ℕ) (hq : q ∈ S) : ν q = 0 ↔ q = k := by
    constructor
    · intro h
      have h0 : q 0 = k 0 := by dsimp [ν] at h; omega
      have h1 : q binarySecond = k binarySecond := by have := hsum hq; omega
      ext i
      refine Fin.cases h0 (fun j ↦ Fin.cases h1 ?_ j) i
      intro j
      have ht := Finsupp.ext_iff.mp (Finset.mem_filter.mp hq).2 j
      simpa only [binaryTailExponent, stripExponent_apply] using ht
    · rintro rfl
      simp [ν]
  have hi : (∫ α, F α ∂AddCircle.haarAddCircle) = (p.coeff k : ℂ) := by
    unfold F
    rw [integral_finsetSum S (fun q _ ↦ hint q)]
    simp_rw [integral_const_mul, integral_angularMonomial]
    by_cases hkS : k ∈ S
    · rw [Finset.sum_eq_single_of_mem k hkS]
      · simp [c,ν]
      · intro q hq hne
        simp [(heq q hq).not.mpr hne]
    · have hzero : p.coeff k = 0 := by
        apply MvPolynomial.notMem_support_iff.mp
        intro h
        exact hkS (Finset.mem_filter.mpr ⟨h,rfl⟩)
      rw [hzero, Int.cast_zero]
      exact Finset.sum_eq_zero fun q hq ↦ by simp [(heq q hq).not.mpr (fun h ↦ hkS (h ▸ hq))]
  simp_rw [he]
  rw [← integral_haarAngle_eq_symmetric, hi]

noncomputable def binarySchurFrequency {r : ℕ} (shape : Fin (r+2) → ℕ) : ℝ :=
  ((shape 0 : ℝ)-shape binarySecond+1)/2

noncomputable def binaryWeylTailCoefficient {r : ℕ} (n d : ℕ) (tail : Fin r → ℕ)
    (β θ : ℝ) : ℂ :=
  (binaryTailSpecialize (binaryHeadOnContour β θ)
    (plethysmWeight (r+2) d n * stripAlternant (weightStaircase (r+2)))).coeff
      (stripExponent (fun i ↦ tail i + weightStaircase r i))

/-- The actual alternating Schur coefficient has the symmetric
one-angle contour representation, at any real tilt. -/
theorem schurMultiplicity_eq_binary_one_angle {r : ℕ}
    (n d : ℕ) (shape : Fin (r+2) → ℕ) (hsize : ∑ i, shape i = d*n) (β : ℝ) :
    (OAI.Problem346.FiniteCharacter.schurMultiplicity n d shape : ℂ) =
      ((2*Real.pi : ℝ)⁻¹ : ℝ) • ∫ θ in -Real.pi..Real.pi,
        binaryWeylTailCoefficient n d (fun i ↦ shape i.succ.succ) β θ *
          Complex.exp (-(binarySchurFrequency shape : ℂ)*binaryVerticalPoint β θ) := by
  let k := stripExponent (fun i ↦ shape i + weightStaircase (r+2) i)
  have hdeg : k.degree = d*n + ∑ i : Fin (r+2), weightStaircase (r+2) i := by
    simp only [k, Finsupp.degree_eq_sum, stripExponent_apply, Finset.sum_add_distrib, hsize]
  have ht : binaryTailExponent k =
      stripExponent (fun i : Fin r ↦ shape i.succ.succ + weightStaircase r i) := by
    ext i
    simp only [binaryTailExponent, stripExponent_apply, k, weightStaircase, Fin.val_succ]
    omega
  have hf : binaryHeadFrequency k = binarySchurFrequency shape := by
    have h₀ : weightStaircase (r+2) 0 = r+1 := by simp [weightStaircase]
    have h₁ : weightStaircase (r+2) binarySecond = r := by simp [weightStaircase,binarySecond]
    simp only [binaryHeadFrequency, binarySchurFrequency, k, stripExponent_apply, h₀,h₁]
    push_cast
    ring
  have he := homogeneousCoeff_eq_binary_one_angle ((plethysmWeight_isHomogeneous (r+2) d n).mul
      (stripAlternant_isHomogeneous (weightStaircase (r+2)))) k hdeg β
  rw [ht,hf] at he
  exact he

private theorem continuous_binaryHeadOnContour_apply (β : ℝ) (i : Fin 2) :
    Continuous (fun θ ↦ binaryHeadOnContour β θ i) := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [binaryHeadOnContour, Fin.cons_zero]
    fun_prop
  · simp only [binaryHeadOnContour, Fin.cons_succ]
    fun_prop

theorem continuous_binaryTailSpecialize_coeff (p : MvPolynomial (Fin (r+2)) ℤ)
    (tail : Fin r →₀ ℕ) (β : ℝ) :
    Continuous (fun θ ↦ (binaryTailSpecialize (binaryHeadOnContour β θ) p).coeff tail) := by
  classical
  simp_rw [binaryTailSpecialize_coeff_eq_sum]
  apply continuous_finsetSum
  intro k _
  split_ifs
  · exact (continuous_const.mul ((continuous_binaryHeadOnContour_apply β 0).pow _)).mul
      ((continuous_binaryHeadOnContour_apply β 1).pow _)
  · exact continuous_const

theorem continuous_binaryWeylTailCoefficient {r : ℕ} (n d : ℕ) (tail : Fin r → ℕ) (β : ℝ) :
    Continuous (binaryWeylTailCoefficient n d tail β) :=
  continuous_binaryTailSpecialize_coeff _ _ β

/-- Subtract the source and target at the level of the true contour
integrand and use the same tilt for both sides. -/
theorem Configuration.multiplicity_difference_eq_binary_one_angle {r : ℕ}
    (x : Configuration r) (β : ℝ) :
    (↑(x.targetMultiplicity - x.sourceMultiplicity) : ℂ) =
      ((2*Real.pi : ℝ)⁻¹ : ℝ) • ∫ θ in -Real.pi..Real.pi,
        (binaryWeylTailCoefficient x.b x.a (fun i : Fin (r+1) ↦ x.rows i.succ.succ) β θ -
          binaryWeylTailCoefficient x.a x.b (fun i : Fin (r+1) ↦ x.rows i.succ.succ) β θ) *
          Complex.exp (-(binarySchurFrequency x.rows : ℂ)*binaryVerticalPoint β θ) := by
  have ht := schurMultiplicity_eq_binary_one_angle x.b x.a x.rows x.size β
  have hs := schurMultiplicity_eq_binary_one_angle x.a x.b x.rows
    (x.size.trans (Nat.mul_comm _ _)) β
  have hc (n d : ℕ) : Continuous (fun θ ↦
      binaryWeylTailCoefficient n d (fun i : Fin (r+1) ↦ x.rows i.succ.succ) β θ *
        Complex.exp (-(binarySchurFrequency x.rows : ℂ)*binaryVerticalPoint β θ)) :=
    (continuous_binaryWeylTailCoefficient _ _ _ _).mul (by unfold binaryVerticalPoint; fun_prop)
  rw [Complex.ofReal_sub, Configuration.targetMultiplicity, Configuration.sourceMultiplicity,
    Complex.ofReal_intCast, Complex.ofReal_intCast, ht,hs, ← smul_sub]
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub ((hc x.b x.a).intervalIntegrable (-Real.pi) Real.pi)
    ((hc x.a x.b).intervalIntegrable (-Real.pi) Real.pi)]

end Foulkes.FixedScale
