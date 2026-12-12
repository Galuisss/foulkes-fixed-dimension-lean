import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

open Filter Topology MeasureTheory
open scoped Real

namespace Foulkes.FixedScale

private theorem integral_cos_gaussian {b : ℝ} (hb : 0 < b) (u : ℝ) :
    (∫ x : ℝ, Real.cos (u * x) * Real.exp (-b * x^2)) =
      Real.sqrt (Real.pi / b) * Real.exp (-u^2 / (4 * b)) := by
  let f (x : ℝ) := Complex.exp (Complex.I * (u : ℂ) * (x : ℂ)) *
    Complex.exp (-(b : ℂ) * (x : ℂ)^2)
  have hb' : 0 < (b : ℂ).re := by simpa
  have hc : Integrable f := by
    have h := integrable_cexp_quadratic hb' (Complex.I * (u : ℂ)) 0
    refine h.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp [f]
    rw [add_zero, Complex.exp_add]
    exact mul_comm _ _
  have hcos (x : ℝ) : (f x).re = Real.cos (u * x) * Real.exp (-b * x^2) := by
    have he : Complex.I * (u : ℂ) * (x : ℂ) = ((u * x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have hg : -(b : ℂ) * (x : ℂ)^2 = ((-b * x^2 : ℝ) : ℂ) := by push_cast; rfl
    dsimp [f]
    rw [he, hg, ← Complex.ofReal_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
  have hroot : ((Real.pi / (b : ℂ)) : ℂ) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (Real.pi / b) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have hdecay : -(u : ℂ)^2 / (4 * (b : ℂ)) = ((-u^2 / (4 * b) : ℝ) : ℂ) := by
    push_cast
    rfl
  have h := congrArg Complex.re (fourierIntegral_gaussian hb' (u : ℂ))
  change (∫ x : ℝ, f x).re = _ at h
  rw [hroot, hdecay, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at h
  have hre : (∫ x : ℝ, (f x).re) = (∫ x : ℝ, f x).re := integral_re hc
  rw [← hre, Complex.ofReal_re] at h
  simpa only [hcos] using h

private theorem gaussian_tendsto_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ ↦ Real.exp (-b * x^2)) atTop (𝓝 0) := by
  have hp : Tendsto (fun x : ℝ ↦ b * x^2) atTop atTop :=
    (tendsto_pow_atTop (show (2 : ℕ) ≠ 0 by decide)).const_mul_atTop hb
  simpa only [Function.comp_def, neg_mul] using
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hp)

/-- The first Gaussian moment paired with the sine phase in the two-row
inversion. Writing the variance as 2b gives the formula in the paper. -/
theorem integral_sin_linear_gaussian {b : ℝ} (hb : 0 < b) (u : ℝ) :
    (∫ x : ℝ, x * Real.sin (u * x) * Real.exp (-b * x^2)) =
      (u / (2 * b)) * Real.sqrt (Real.pi / b) * Real.exp (-u^2 / (4 * b)) := by
  let G (x : ℝ) := Real.exp (-b * x^2)
  let L (x : ℝ) := x * Real.sin (u * x) * G x
  let R (x : ℝ) := Real.cos (u * x) * G x
  let A (x : ℝ) := Real.sin (u * x) * G x
  have hs : Continuous (fun x : ℝ ↦ Real.sin (u * x)) := by fun_prop
  have hc : Continuous (fun x : ℝ ↦ Real.cos (u * x)) := by fun_prop
  have hiG : Integrable G := integrable_exp_neg_mul_sq hb
  have hiR : Integrable R := hiG.bdd_mul hc.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hiL : Integrable L := by
    have h := (integrable_mul_exp_neg_mul_sq hb).mul_bdd hs.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
    simpa only [L, G, mul_assoc, mul_comm (Real.exp _)] using h
  have hd (x : ℝ) : HasDerivAt A (u * R x - (2 * b) * L x) x := by
    have hsin := ((hasDerivAt_id x).const_mul u).sin
    have hgauss := (((hasDerivAt_id x).pow 2).const_mul (-b)).exp
    convert hsin.mul hgauss using 1
    · funext y
      simp only [A, G, id_eq, Pi.mul_apply, Pi.pow_apply]
    · simp only [R, L, G, id_eq, Pi.pow_apply, mul_one, Nat.cast_ofNat,
        show (2 : ℕ) - 1 = 1 by decide, pow_one]
      ring
  have hA₀ : Tendsto A atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := G)
    · exact Eventually.of_forall fun x ↦ by
        change ‖Real.sin (u * x) * Real.exp (-b * x^2)‖ ≤ Real.exp (-b * x^2)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (u * x))
          (Real.exp_pos _).le).trans_eq (one_mul _)
    · exact gaussian_tendsto_zero hb
  have hA₁ : Tendsto (fun x : ℝ ↦ A (-x)) atTop (𝓝 0) := by
    have he : (fun x : ℝ ↦ A (-x)) = fun x ↦ - A x := by
      funext x
      simp [A, G, mul_neg]
    rw [he]
    simpa using hA₀.neg
  have hI : Integrable (fun x ↦ u * R x - (2 * b) * L x) :=
    (hiR.const_mul u).sub (hiL.const_mul (2 * b))
  have ht := intervalIntegral_tendsto_integral hI tendsto_neg_atTop_atBot tendsto_id
  have hborder : Tendsto (fun x : ℝ ↦ A x - A (-x)) atTop (𝓝 0) := by
    simpa only [sub_zero] using hA₀.sub hA₁
  have ht' := ht.congr (fun x ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y) hI.intervalIntegrable)
  have hzero := tendsto_nhds_unique ht' hborder
  rw [integral_sub (hiR.const_mul u) (hiL.const_mul (2 * b)), integral_const_mul,
    integral_const_mul] at hzero
  have hcos := integral_cos_gaussian hb u
  change (∫ x : ℝ, R x) = _ at hcos
  rw [hcos] at hzero
  change (∫ x : ℝ, L x) = _
  calc
    _ = (u * (Real.sqrt (Real.pi / b) * Real.exp (-u^2 / (4 * b)))) / (2 * b) :=
      (eq_div_iff (mul_pos (by norm_num) hb).ne').2 (by linarith only [hzero])
    _ = _ := by ring

theorem integral_sin_linear_gaussian_pos {b u : ℝ} (hb : 0 < b) (hu : 0 < u) :
    0 < ∫ x : ℝ, x * Real.sin (u * x) * Real.exp (-b * x^2) := by
  rw [integral_sin_linear_gaussian hb]
  positivity


theorem integral_sin_linear_gaussian_bounds {b u B : ℝ} (hb : 0 < b) (hu : 0 ≤ u)
    (hB : u^2 ≤ B * b) :
    (u / (2 * b)) * Real.sqrt (Real.pi / b) * Real.exp (-B / 4) ≤
      (∫ x : ℝ, x * Real.sin (u * x) * Real.exp (-b * x^2)) ∧
    (∫ x : ℝ, x * Real.sin (u * x) * Real.exp (-b * x^2)) ≤
      (u / (2 * b)) * Real.sqrt (Real.pi / b) := by
  rw [integral_sin_linear_gaussian hb]
  have hp : 0 ≤ (u / (2 * b)) * Real.sqrt (Real.pi / b) := by positivity
  constructor
  · apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hp
    have h := (div_le_div_of_nonneg_right hB (show 0 ≤ 4 * b by positivity))
    have he : B * b / (4 * b) = B / 4 := by field_simp
    rw [he] at h
    simpa only [neg_div] using neg_le_neg h
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (show 0 ≤ 4 * b by positivity))) hp).trans_eq (mul_one _)

theorem integral_odd_gaussian (b : ℝ) : (∫ x : ℝ, x * Real.exp (-b * x^2)) = 0 := by
  let f (x : ℝ) := x * Real.exp (-b * x^2)
  have he : (fun x : ℝ ↦ f (-x)) = fun x ↦ -f x := by
    funext x
    simp [f]
  have hi := integral_neg_eq_self f volume
  change (∫ x : ℝ, f (-x)) = (∫ x : ℝ, f x) at hi
  rw [he, integral_neg] at hi
  linarith only [hi]


/-- The zero-tilt amplitude has a uniform quadratic bound at all shifts
allowed by p cross-Weyl factors. -/
theorem binary_sine_amplitude_bound {θ u u₀ : ℝ} {p : ℕ}
    (hu₀ : 1 / 2 ≤ u₀) (hu : |u - u₀| ≤ (p : ℝ) / 2) :
    |2 * Real.sin (θ / 2) * Real.sin (u * θ)| ≤
      (1 + (p : ℝ)) * u₀ * θ^2 := by
  have hu₀' : 0 ≤ u₀ := by linarith
  have hu' : |u| ≤ (1 + (p : ℝ)) * u₀ := by
    calc
      _ = |u₀ + (u - u₀)| := by ring_nf
      _ ≤ u₀ + (p : ℝ) / 2 :=
        (abs_add_le u₀ (u - u₀)).trans (by rw [abs_of_nonneg hu₀']; exact add_le_add_right hu _)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hu₀ (Nat.cast_nonneg p : 0 ≤ (p : ℝ))]
  calc
    _ = 2 * |Real.sin (θ / 2)| * |Real.sin (u * θ)| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * |θ / 2| * |u * θ| := by
      have h1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := θ / 2))
        (show (0 : ℝ) ≤ 2 by norm_num)
      exact mul_le_mul h1 (Real.abs_sin_le_abs (x := u * θ)) (abs_nonneg _) (by positivity)
    _ = |u| * θ^2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, ← sq_abs θ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hu' (sq_nonneg _)

end Foulkes.FixedScale
