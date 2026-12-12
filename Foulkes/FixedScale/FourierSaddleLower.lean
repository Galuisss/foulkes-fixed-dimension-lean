import Foulkes.FixedScale.EulerFourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory Foulkes.Finite

namespace Foulkes.FixedScale

/-- The positive Gaussian mass after rescaling each independent coordinate. -/
theorem integral_diagonal_gaussian {ι : Type*} [Fintype ι] (q : ι → ℝ) :
    (∫ t : ι → ℝ, Real.exp (-∑ i, q i * (t i)^2)) =
      ∏ i, Real.sqrt (Real.pi / q i) := by
  have he (t : ι → ℝ) : Real.exp (-∑ i, q i * (t i)^2) =
      ∏ i, Real.exp (-q i * (t i)^2) := by
    simp_rw [neg_mul]
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  simp_rw [he]
  rw [integral_fintype_prod_volume_eq_prod (fun i (x : ℝ) ↦ Real.exp (-q i * x^2))]
  simp_rw [integral_gaussian]

/-- An L¹ approximation by a real model gives a lower bound on the exact
Schur multiplicity, with both count and spatial contour radii included. -/
theorem schurMultiplicity_lower_of_euler_L1 {r : ℕ} (n d : ℕ)
    (shape : Fin r → ℕ) (ρ : Fin r → ℝ) (τ : ℝ) (hρ : ∀ i, 0 < ρ i) (hτ : 0 < τ)
    (hconv : ∀ α : InnerWeights r d, τ * (∏ i, ρ i ^ α.val i) < 1)
    {g : (Fin r → Angle) × Angle → ℝ} (hg : Integrable g (eulerWeylMeasure r)) {E : ℝ}
    (hE : (∫ z, ‖eulerWeylIntegrand n d shape (fun i ↦ (ρ i : ℂ)) (τ : ℂ) z - (g z : ℂ)‖
      ∂eulerWeylMeasure r) ≤ E) :
    ((∫ z, g z ∂eulerWeylMeasure r) - E) /
      (τ^n * ∏ i, (ρ i) ^ (shape i + weightStaircase r i)) ≤
      (OAI.Problem346.FiniteCharacter.schurMultiplicity n d shape : ℝ) := by
  let F := eulerWeylIntegrand n d shape (fun i ↦ (ρ i : ℂ)) (τ : ℂ)
  let μ := eulerWeylMeasure r
  let mass : ℝ := ∫ z, g z ∂μ
  have hconv' (α : InnerWeights r d) :
      ‖(τ : ℂ)‖ * (∏ i, ‖(ρ i : ℂ)‖ ^ α.val i) < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ,
      fun i ↦ abs_of_pos (hρ i)] using hconv α
  have hInt : Integrable F μ := integrable_eulerWeylIntegrand n d shape _ _ hconv'
  have hmodel : Integrable (fun z ↦ (g z : ℂ)) μ := hg.ofReal
  have hMass : (∫ z, (g z : ℂ) ∂μ) = (mass : ℂ) := integral_complex_ofReal
  have hL1 : ‖(∫ z, F z ∂μ) - (mass : ℂ)‖ ≤ E := by
    rw [← hMass, ← integral_sub hInt hmodel]
    exact (norm_integral_le_integral_norm _).trans hE
  have heq :
      (((OAI.Problem346.FiniteCharacter.schurMultiplicity n d shape : ℝ) * τ^n *
         (∏ i, ρ i ^ (shape i + weightStaircase r i)) : ℝ) : ℂ) = ∫ z, F z ∂μ := by
    push_cast
    exact schurMultiplicity_mul_radii_eq_euler_product_integral n d shape _ _ hconv'
  have hRe := congrArg Complex.re heq
  simp only [Complex.ofReal_re] at hRe
  have hReErr := (abs_le.1 ((Complex.abs_re_le_norm _).trans hL1)).1
  rw [Complex.sub_re, Complex.ofReal_re, ← hRe] at hReErr
  have hrad : 0 < τ^n * ∏ i, (ρ i) ^ (shape i + weightStaircase r i) :=
    mul_pos (pow_pos hτ _) (Finset.prod_pos fun i _ ↦ pow_pos (hρ i) _)
  apply (div_le_iff₀ hrad).2
  simpa only [mul_assoc] using (show mass - E ≤
    (OAI.Problem346.FiniteCharacter.schurMultiplicity n d shape : ℝ) * τ^n *
      (∏ i, ρ i^ (shape i + weightStaircase r i)) by linarith only [hReErr])


/-- A centered Fourier model whose mass exceeds its L¹ error by
p exp(P) gives the corresponding multiplicity lower bound in log
coordinates. -/
theorem schurMultiplicity_lower_of_centered_euler_model {r : ℕ} (n d : ℕ)
    (shape : Fin r → ℕ) (v : Fin r → ℝ) (u p P : ℝ)
    (hconv : ∀ α : InnerWeights r d, Real.exp u * (∏ i, (Real.exp (v i)) ^ α.val i) < 1)
    {g : (Fin r → Angle) × Angle → ℝ} (hg : Integrable g (eulerWeylMeasure r))
    (he : p * Real.exp P ≤ (∫ z, g z ∂eulerWeylMeasure r) -
      ∫ z, ‖eulerWeylIntegrand n d shape (fun i ↦ (Real.exp (v i) : ℂ))
        (Real.exp u : ℂ) z - (g z : ℂ)‖ ∂eulerWeylMeasure r) :
    p * Real.exp (P - n * u - ∑ i, (shape i + weightStaircase r i : ℕ) * v i) ≤
      (OAI.Problem346.FiniteCharacter.schurMultiplicity n d shape : ℝ) := by
  let C := (n : ℝ) * u + ∑ i, (shape i + weightStaircase r i : ℕ) * v i
  have hrad : (Real.exp u)^n * ∏ i, (Real.exp (v i))^(shape i + weightStaircase r i) =
      Real.exp C := by
    simp_rw [← Real.exp_nat_mul]
    rw [← Real.exp_sum, ← Real.exp_add]
  have h := schurMultiplicity_lower_of_euler_L1 n d shape (fun i ↦ Real.exp (v i)) (Real.exp u)
    (fun _ ↦ Real.exp_pos _) (Real.exp_pos _) hconv hg le_rfl
  rw [hrad] at h
  calc
    _ = (p * Real.exp P) / Real.exp C := by
      rw [show P - (n : ℝ) * u - (∑ i, (shape i + weightStaircase r i : ℕ) * v i) = P - C by
        dsimp [C]; ring, Real.exp_sub, mul_div_assoc]
    _ ≤ _ := (div_le_div_of_nonneg_right he (Real.exp_pos C).le).trans h

end Foulkes.FixedScale
