import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Cauchy bounds for complex Taylor remainders

Adapted from google-deepmind/formal-papers,
`PaperLib/Probability/CentralLimitTheorem/ProfileEdgeworth/SaddleBound.lean`.
The standalone disk bound is extracted from the lattice saddle-point
module and placed in the Foulkes namespace.
-/

open scoped Topology BigOperators
open Filter MeasureTheory Set

namespace Foulkes.PaperLib

/-- Quantitative complex Taylor remainder estimate on `Metric.closedBall 0 R`: if `f` is complex
differentiable on the closed disk of radius `R > 0` with `‖f z‖ ≤ M` on the boundary sphere and
`‖s‖ ≤ R / 2`, then the `(r + 1)`-st Taylor remainder at `s` has norm at most
`2 M (‖s‖ / R)^(r + 1)`. -/
theorem norm_sub_taylor_sum_le_of_differentiableOn_closedBall {f : ℂ → ℂ} {R M : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.closedBall 0 R))
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖f z‖ ≤ M) {s : ℂ} (hs : ‖s‖ ≤ R / 2) (r : ℕ) :
    ‖f s - ∑ j ∈ Finset.range (r + 1),
        ((Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j f 0) * s ^ j‖ ≤
      2 * M * (‖s‖ / R) ^ (r + 1) := by
  have hs_lt : ‖s‖ < R := by linarith
  have hs_ball : s ∈ Metric.ball (0 : ℂ) R := by simpa using hs_lt
  have hf_cont : ContinuousOn f (Metric.sphere (0 : ℂ) R) :=
    hf.continuousOn.mono Metric.sphere_subset_closedBall
  have hz_ne : ∀ z ∈ Metric.sphere (0 : ℂ) R, z ≠ 0 := fun z hz h0 ↦ by
    have hnorm : ‖z‖ = R := by simpa using hz
    subst h0; simp at hnorm; linarith
  have hzs_sub_ge : ∀ z ∈ Metric.sphere (0 : ℂ) R, R / 2 ≤ ‖z - s‖ := fun z hz ↦ by
    have hnorm : ‖z‖ = R := by simpa using hz
    have htri := norm_sub_norm_le z s
    linarith
  have hzs_ne : ∀ z ∈ Metric.sphere (0 : ℂ) R, z - s ≠ 0 := fun z hz hsub ↦ by
    have hge := hzs_sub_ge z hz
    rw [hsub, norm_zero] at hge
    linarith
  have hcauchy_s := hf.circleIntegral_sub_inv_smul hs_ball
  simp only [smul_eq_mul] at hcauchy_s
  have hcauchy_j : ∀ j : ℕ,
      (∮ z in C(0, R), s ^ j * ((1 / z ^ (j + 1)) * f z)) =
        (2 * (Real.pi : ℂ) * Complex.I) *
          (((Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j f 0) * s ^ j) := fun j ↦ by
    have hj := hf.circleIntegral_one_div_sub_center_pow_smul hR j
    simp only [sub_zero, smul_eq_mul] at hj
    rw [circleIntegral.integral_const_mul, hj]
    ring
  have hint_main : CircleIntegrable (fun z ↦ (z - s)⁻¹ * f z) 0 R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    exact (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) hzs_ne).mul hf_cont
  have hint_j : ∀ j ∈ Finset.range (r + 1),
      CircleIntegrable (fun z ↦ s ^ j * ((1 / z ^ (j + 1)) * f z)) 0 R := fun j _ ↦ by
    refine ContinuousOn.circleIntegrable hR.le ?_
    refine continuousOn_const.mul ((continuousOn_const.div (continuousOn_id.pow (j + 1)) ?_).mul
      hf_cont)
    intro z hz
    exact pow_ne_zero (j + 1) (hz_ne z hz)
  have hsum_int : CircleIntegrable
      (fun z ↦ ∑ j ∈ Finset.range (r + 1), s ^ j * ((1 / z ^ (j + 1)) * f z)) 0 R := by
    rw [circleIntegrable_def]
    refine (IntervalIntegrable.sum (Finset.range (r + 1)) fun j hj ↦
      (circleIntegrable_def _ 0 R).mp (hint_j j hj)).congr ?_
    intro θ _
    exact Finset.sum_apply θ _ _
  have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hdiff_eq : f s - ∑ j ∈ Finset.range (r + 1),
      ((Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j f 0) * s ^ j =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ z in C(0, R), ((z - s)⁻¹ * f z -
          ∑ j ∈ Finset.range (r + 1), s ^ j * ((1 / z ^ (j + 1)) * f z)) := by
    rw [circleIntegral.integral_sub hint_main hsum_int, circleIntegral.integral_fun_sum hint_j,
      hcauchy_s, Finset.sum_congr rfl fun j _ ↦ hcauchy_j j, ← Finset.mul_sum, smul_eq_mul]
    field_simp [h2piI_ne]
  have hgeom : ∀ z ∈ Metric.sphere (0 : ℂ) R,
      (z - s)⁻¹ - ∑ j ∈ Finset.range (r + 1), s ^ j * (1 / z ^ (j + 1)) =
        (s / z) ^ (r + 1) / (z - s) := fun z hz ↦ by
    have hzne : z ≠ 0 := hz_ne z hz
    have hzsne : z - s ≠ 0 := hzs_ne z hz
    have htel : (1 - s / z) * ∑ j ∈ Finset.range (r + 1), (s / z) ^ j =
        1 - (s / z) ^ (r + 1) := by
      have h := mul_geom_sum (s / z) (r + 1)
      linear_combination -h
    have hsum_eq : ∑ j ∈ Finset.range (r + 1), s ^ j * (1 / z ^ (j + 1)) =
        z⁻¹ * ∑ j ∈ Finset.range (r + 1), (s / z) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_pow, pow_succ]
      field_simp [hzne]
    rw [hsum_eq]
    have h1 : 1 - s / z = (z - s) / z := by field_simp [hzne]
    rw [h1] at htel
    apply mul_left_cancel₀ hzsne
    have hmul : (z - s) * (z⁻¹ * ∑ j ∈ Finset.range (r + 1), (s / z) ^ j) =
        1 - (s / z) ^ (r + 1) := by
      calc (z - s) * (z⁻¹ * ∑ j ∈ Finset.range (r + 1), (s / z) ^ j)
          = ((z - s) / z) * ∑ j ∈ Finset.range (r + 1), (s / z) ^ j := by ring
        _ = 1 - (s / z) ^ (r + 1) := htel
    rw [mul_sub, mul_inv_cancel₀ hzsne, hmul, mul_div_cancel₀ _ hzsne]
    ring
  have hcongr : ∮ z in C(0, R), ((z - s)⁻¹ * f z -
      ∑ j ∈ Finset.range (r + 1), s ^ j * ((1 / z ^ (j + 1)) * f z)) =
      ∮ z in C(0, R), ((s / z) ^ (r + 1) / (z - s)) * f z := by
    refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
    have hpull : (z - s)⁻¹ * f z -
        ∑ j ∈ Finset.range (r + 1), s ^ j * ((1 / z ^ (j + 1)) * f z) =
        ((z - s)⁻¹ - ∑ j ∈ Finset.range (r + 1), s ^ j * (1 / z ^ (j + 1))) * f z := by
      rw [sub_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull, hgeom z hz]
  rw [hdiff_eq, hcongr]
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) R,
      ‖((s / z) ^ (r + 1) / (z - s)) * f z‖ ≤ (2 * M / R) * (‖s‖ / R) ^ (r + 1) := fun z hz ↦ by
    have hnormz : ‖z‖ = R := by simpa using hz
    have hinv_le : ‖z - s‖⁻¹ ≤ (R / 2)⁻¹ :=
      inv_anti₀ (by positivity) (hzs_sub_ge z hz)
    rw [norm_mul, norm_div, norm_pow, norm_div, hnormz, div_eq_mul_inv]
    calc (‖s‖ / R) ^ (r + 1) * ‖z - s‖⁻¹ * ‖f z‖
        ≤ (‖s‖ / R) ^ (r + 1) * (R / 2)⁻¹ * M := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (hb z hz)
            (norm_nonneg _) (by positivity)
      _ = (2 * M / R) * (‖s‖ / R) ^ (r + 1) := by field_simp [hR.ne']
  calc ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
        ∮ z in C(0, R), ((s / z) ^ (r + 1) / (z - s)) * f z‖
      ≤ R * ((2 * M / R) * (‖s‖ / R) ^ (r + 1)) :=
        circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hbound
    _ = 2 * M * (‖s‖ / R) ^ (r + 1) := by field_simp [hR.ne']

end Foulkes.PaperLib
