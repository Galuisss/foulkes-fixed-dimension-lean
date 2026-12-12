import Foulkes.Transition.ColoredCountEvaluation
import Foulkes.Transition.ComplexShell
import Foulkes.FixedScale.EulerFourier

namespace Foulkes.FixedScale.Transition

open Finset MeasureTheory Filter Topology
open scoped BigOperators
noncomputable section

local instance : Fact (0 < (2:ℝ)*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

private theorem fourier_norm (k : ℤ) (θ : Angle) : ‖fourier k θ‖ = 1 := Circle.norm_coe _

/-- One-dimensional Fourier inversion for an absolutely summable
sequence of count coefficients. -/
theorem countCoeff_eq_integral_of_absSummable (a : ℕ → ℂ)
    (ha : Summable fun j => ‖a j‖) (G : Angle → ℂ)
    (hG : ∀ θ, HasSum (fun j : ℕ => a j*fourier (j:ℤ) θ) (G θ)) (j : ℕ) :
    a j = ∫ θ : Angle, G θ*fourier (-(j:ℤ)) θ ∂AddCircle.haarAddCircle := by
  let F (N : ℕ) (θ : Angle) :=
    (∑ i ∈ range (N+1), a i*fourier (i:ℤ) θ)*fourier (-(j:ℤ)) θ
  let μ := (AddCircle.haarAddCircle : Measure Angle)
  have hpartial (N : ℕ) : AEMeasurable (F N) μ := by
    apply Continuous.aemeasurable
    unfold F
    have H (i : ℕ) : Continuous (fun θ : Angle => a i*fourier (i:ℤ) θ) :=
      continuous_const.mul (fourier (i:ℤ)).continuous
    exact (continuous_finsetSum (range (N+1)) (fun i _ => H i)).mul
      (fourier (-(j:ℤ))).continuous
  have hbound (N : ℕ) : ∀ᵐ θ ∂μ, ‖F N θ‖ ≤ ∑' j, ‖a j‖ := by
    apply ae_of_all
    intro θ
    rw [show ‖F N θ‖ = ‖∑ i ∈ range (N+1), a i*fourier (i:ℤ) θ‖ by
      simp [F]]
    exact (norm_sum_le _ _).trans (by
      simp only [norm_mul,fourier_norm,mul_one]
      exact ha.sum_le_tsum _ (fun _ _ => norm_nonneg _))
  have hlim (θ : Angle) : Tendsto (fun N => F N θ) atTop
      (𝓝 (G θ*fourier (-(j:ℤ)) θ)) :=
    (((hG θ).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)).mul_const _
  have h := tendsto_integral_of_dominated_convergence (fun _ : Angle => ∑' j, ‖a j‖)
    (fun N => (hpartial N).aestronglyMeasurable) (integrable_const _) hbound (ae_of_all _ hlim)
  have hterm (i : ℕ) : Integrable (fun θ : Angle => a i*fourier ((i:ℤ)-(j:ℤ)) θ) μ := by
    exact (continuous_const.mul (fourier _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hFin (N : ℕ) (hN : j ≤ N) : (∫ θ, F N θ ∂μ) = a j := by
    have he (θ : Angle) : F N θ = ∑ i ∈ range (N+1), a i*fourier ((i:ℤ)-(j:ℤ)) θ := by
      dsimp only [F]
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_assoc,← fourier_add,sub_eq_add_neg]
    simp_rw [he]
    rw [integral_finsetSum _ (fun i _ => hterm i)]
    simp only [integral_const_mul,μ,integral_angularMonomial,mul_ite,mul_one,mul_zero,
      sub_eq_zero,Nat.cast_inj,Finset.sum_ite_eq',mem_range.mpr (Nat.lt_succ_iff.mpr hN),
      ite_true]
  have hconst : Tendsto (fun N => ∫ θ, F N θ ∂μ) atTop (𝓝 (a j)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop j).mono fun N hN => (hFin N hN).symm)
  exact tendsto_nhds_unique hconst h

theorem coeff_fractionalPair_eq_subst {r a b : ℕ} (j : ℕ) (t : ℝ) :
    PowerSeries.coeff j (CountCurve.fractional (CountCurve.colors r a) j (1-t) *
        CountCurve.fractional (CountCurve.colors r b) j t) =
      PowerSeries.coeff j (
        (PowerSeries.binomialSeries ℝ (1-t)).subst (CountCurve.colors r a-1) *
        (PowerSeries.binomialSeries ℝ t).subst (CountCurve.colors r b-1)) := by
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  apply sum_congr rfl
  intro k hk
  rw [CountCurve.coeff_fractional_eq_subst _ (logOf_colors_constantCoeff r a) (1-t)
      ((HasAntidiagonal.antidiagonal.fst_le hk).trans (Nat.le_succ _)),
    CountCurve.coeff_fractional_eq_subst _ (logOf_colors_constantCoeff r b) t
      ((HasAntidiagonal.antidiagonal.snd_le hk).trans (Nat.le_succ _))]

/-- The mixed positive-color product at any admissible complex count radius. -/
theorem eval_mixedColorProduct_hasSum {r a b : ℕ} (u : Fin (r+2) → ℂ) (z : ℂ)
    (t : ℝ)
    (hconv₀ : ∀ i : PositiveAlphabet r a, ‖z*positiveWeight u i‖ < 1)
    (hconv₁ : ∀ i : PositiveAlphabet r b, ‖z*positiveWeight u i‖ < 1) :
    let P := (PowerSeries.binomialSeries ℝ (1-t)).subst (CountCurve.colors r a-1)
    let Q := (PowerSeries.binomialSeries ℝ t).subst (CountCurve.colors r b-1)
    (Summable fun k => ‖PowerSeries.coeff k (evalCountSeries u z (P*Q))‖) ∧
    HasSum (fun k => PowerSeries.coeff k (evalCountSeries u z (P*Q)))
      (Complex.exp ((1-t)*complexPositiveCountPressure a u z +
        t*complexPositiveCountPressure b u z)) := by
  obtain ⟨hp,hP⟩ := eval_fractionalColor_hasSum u z (1-t) hconv₀
  obtain ⟨hq,hQ⟩ := eval_fractionalColor_hasSum u z t hconv₁
  dsimp only
  rw [map_mul]
  have hS := CountCurve.summable_norm_coeff_mul hp hq
  refine ⟨hS,hS.of_norm.hasSum_iff.mpr ?_⟩
  rw [CountCurve.tsum_coeff_mul hp hq,hP.tsum_eq,hQ.tsum_eq,← Complex.exp_add]
  simp only [Complex.ofReal_sub,Complex.ofReal_one,complexPositiveCountPressure]

/-- Exact count inversion for the mixed positive-color factor used by
the actual finite count interpolation. -/
theorem mixedColorCoeff_eq_countIntegral {r a b : ℕ} (u : Fin (r+2) → ℂ) (z : ℂ)
    (t : ℝ) (j : ℕ)
    (hconv₀ : ∀ i : PositiveAlphabet r a, ‖z*positiveWeight u i‖ < 1)
    (hconv₁ : ∀ i : PositiveAlphabet r b, ‖z*positiveWeight u i‖ < 1) :
    z^j * (MvPolynomial.eval₂Hom Complex.ofRealHom u)
      (PowerSeries.coeff j (CountCurve.fractional (CountCurve.colors r a) j (1-t) *
        CountCurve.fractional (CountCurve.colors r b) j t)) =
    ∫ θ : Angle,
      Complex.exp ((1-t)*complexPositiveCountPressure a u (z*fourier 1 θ) +
        t*complexPositiveCountPressure b u (z*fourier 1 θ)) *
      fourier (-(j:ℤ)) θ ∂AddCircle.haarAddCircle := by
  let P := (PowerSeries.binomialSeries ℝ (1-t)).subst (CountCurve.colors r a-1)
  let Q := (PowerSeries.binomialSeries ℝ t).subst (CountCurve.colors r b-1)
  rw [coeff_fractionalPair_eq_subst j t,← coeff_evalCountSeries]
  change PowerSeries.coeff j (evalCountSeries u z (P*Q)) = _
  have hP := (eval_fractionalColor_hasSum u z (1-t) hconv₀).1
  have hQ := (eval_fractionalColor_hasSum u z t hconv₁).1
  refine countCoeff_eq_integral_of_absSummable
    (fun k => PowerSeries.coeff k (evalCountSeries u z (P*Q)))
    (by rw [map_mul]; exact CountCurve.summable_norm_coeff_mul hP hQ) _ ?_ j
  intro θ
  have hm (w : ℂ) : ‖z*fourier 1 θ*w‖ = ‖z*w‖ := by
    simp only [norm_mul,fourier_norm,mul_one]
  have hP' := eval_fractionalColor_hasSum (d:=a) u (z*fourier 1 θ) (1-t) (by simpa only [hm] using hconv₀)
  have hQ' := eval_fractionalColor_hasSum (d:=b) u (z*fourier 1 θ) t (by simpa only [hm] using hconv₁)
  have he (n : ℕ) :
      PowerSeries.coeff n (evalCountSeries u z (P*Q)) * fourier (n:ℤ) θ =
        PowerSeries.coeff n (evalCountSeries u (z*fourier 1 θ) (P*Q)) := by
    rw [coeff_evalCountSeries,coeff_evalCountSeries,mul_pow,angularMonomial_pow]
    ring
  simp_rw [he]
  rw [map_mul]
  apply (CountCurve.summable_norm_coeff_mul hP'.1 hQ'.1).of_norm.hasSum_iff.mpr
  rw [CountCurve.tsum_coeff_mul hP'.1 hQ'.1,hP'.2.tsum_eq,hQ'.2.tsum_eq,← Complex.exp_add]
  simp only [Complex.ofReal_sub,Complex.ofReal_one,complexPositiveCountPressure]

/-- The mixed positive-color series with its logarithmic count insertion. -/
theorem eval_mixedColorInsertion_hasSum {r a b : ℕ} (u : Fin (r+2) → ℂ) (z : ℂ)
    (t : ℝ)
    (hz₀ : ∀ i : PositiveAlphabet r a, ‖z*positiveWeight u i‖ < 1)
    (hz₁ : ∀ i : PositiveAlphabet r b, ‖z*positiveWeight u i‖ < 1) :
    let P := (PowerSeries.binomialSeries ℝ (1-t)).subst (CountCurve.colors r a-1)
    let Q := (PowerSeries.binomialSeries ℝ t).subst (CountCurve.colors r b-1)
    let D := PowerSeries.logOf (CountCurve.colors r b)-PowerSeries.logOf (CountCurve.colors r a)
    (Summable fun k => ‖PowerSeries.coeff k (evalCountSeries u z ((P*Q)*D))‖) ∧
    HasSum (fun k => PowerSeries.coeff k (evalCountSeries u z ((P*Q)*D)))
      (Complex.exp ((1-t)*complexPositiveCountPressure a u z + t*complexPositiveCountPressure b u z) *
        (complexPositiveCountPressure b u z-complexPositiveCountPressure a u z)) := by
  let P := (PowerSeries.binomialSeries ℝ (1-t)).subst (CountCurve.colors r a-1)
  let Q := (PowerSeries.binomialSeries ℝ t).subst (CountCurve.colors r b-1)
  let D := PowerSeries.logOf (CountCurve.colors r b)-PowerSeries.logOf (CountCurve.colors r a)
  change (Summable fun k => ‖PowerSeries.coeff k (evalCountSeries u z ((P*Q)*D))‖) ∧ _
  obtain ⟨hp,hP⟩ := eval_fractionalColor_hasSum u z (1-t) hz₀
  obtain ⟨hq,hQ⟩ := eval_fractionalColor_hasSum u z t hz₁
  obtain ⟨ha,hA⟩ := eval_logOf_colors_hasSum u z hz₀
  obtain ⟨hb,hB⟩ := eval_logOf_colors_hasSum u z hz₁
  have hd : Summable (fun k => ‖PowerSeries.coeff k (evalCountSeries u z D)‖) := by
    simp only [D,map_sub]
    exact (hb.add ha).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
  have hD : HasSum (fun k => PowerSeries.coeff k (evalCountSeries u z D))
      (complexPositiveCountPressure b u z-complexPositiveCountPressure a u z) := by
    simpa only [D,map_sub,complexPositiveCountPressure] using hB.sub hA
  rw [map_mul,map_mul]
  have hS := CountCurve.summable_norm_coeff_mul (CountCurve.summable_norm_coeff_mul hp hq) hd
  refine ⟨hS,hS.of_norm.hasSum_iff.mpr ?_⟩
  rw [CountCurve.tsum_coeff_mul (CountCurve.summable_norm_coeff_mul hp hq) hd,
    CountCurve.tsum_coeff_mul hp hq,hP.tsum_eq,hQ.tsum_eq,hD.tsum_eq,← Complex.exp_add]
  simp only [Complex.ofReal_sub,Complex.ofReal_one,complexPositiveCountPressure]

/-- The logarithmic insertion from differentiating the color
interpolation is preserved by exact count Fourier inversion. -/
theorem mixedColorInsertion_eq_countIntegral {r a b : ℕ} (u : Fin (r+2) → ℂ) (z : ℂ)
    (t : ℝ) (j : ℕ)
    (hconv₀ : ∀ i : PositiveAlphabet r a, ‖z*positiveWeight u i‖ < 1)
    (hconv₁ : ∀ i : PositiveAlphabet r b, ‖z*positiveWeight u i‖ < 1) :
    let P := (PowerSeries.binomialSeries ℝ (1-t)).subst (CountCurve.colors r a-1)
    let Q := (PowerSeries.binomialSeries ℝ t).subst (CountCurve.colors r b-1)
    let D := PowerSeries.logOf (CountCurve.colors r b)-PowerSeries.logOf (CountCurve.colors r a)
    z^j * (MvPolynomial.eval₂Hom Complex.ofRealHom u) (PowerSeries.coeff j ((P*Q)*D)) =
    ∫ θ : Angle,
      Complex.exp ((1-t)*complexPositiveCountPressure a u (z*fourier 1 θ) +
        t*complexPositiveCountPressure b u (z*fourier 1 θ)) *
      (complexPositiveCountPressure b u (z*fourier 1 θ) -
        complexPositiveCountPressure a u (z*fourier 1 θ)) *
      fourier (-(j:ℤ)) θ ∂AddCircle.haarAddCircle := by
  let P := (PowerSeries.binomialSeries ℝ (1-t)).subst (CountCurve.colors r a-1)
  let Q := (PowerSeries.binomialSeries ℝ t).subst (CountCurve.colors r b-1)
  let D := PowerSeries.logOf (CountCurve.colors r b)-PowerSeries.logOf (CountCurve.colors r a)
  change z^j*(MvPolynomial.eval₂Hom Complex.ofRealHom u)
        (PowerSeries.coeff j ((P*Q)*D)) = _
  rw [← coeff_evalCountSeries]
  refine countCoeff_eq_integral_of_absSummable
    (fun k => PowerSeries.coeff k (evalCountSeries u z ((P*Q)*D)))
    (eval_mixedColorInsertion_hasSum u z t hconv₀ hconv₁).1 _ ?_ j
  intro θ
  have hm (w : ℂ) : ‖z*fourier 1 θ*w‖ = ‖z*w‖ := by
    simp only [norm_mul,fourier_norm,mul_one]
  have hphase := eval_mixedColorInsertion_hasSum u (z*fourier 1 θ) t (by simpa only [hm] using hconv₀)
    (by simpa only [hm] using hconv₁)
  have he (n : ℕ) :
      PowerSeries.coeff n (evalCountSeries u z ((P*Q)*D)) * fourier (n:ℤ) θ =
        PowerSeries.coeff n (evalCountSeries u (z*fourier 1 θ) ((P*Q)*D)) := by
    rw [coeff_evalCountSeries,coeff_evalCountSeries,mul_pow,angularMonomial_pow]
    ring
  simp only [he]
  exact hphase.2

end
end Foulkes.FixedScale.Transition
