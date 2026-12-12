import Foulkes.Transition.CountMajorant

namespace Foulkes.FixedScale.Transition

open Finset Real CountCurve PowerSeries Foulkes.Finite
open scoped BigOperators Classical
noncomputable section

/-- One exact mixed count coefficient, evaluated on the spatial contour and
weighted by the count radius. -/
def emptyCountColorTerm {r : ℕ} (x : Configuration r) (t : ℝ)
    (u : Fin (r+2) → ℂ) (ξ : ℝ) (j : ℕ) : ℂ :=
  (exp ξ : ℂ)^j * MvPolynomial.eval₂Hom Complex.ofRealHom u (mixedColorCoeff x j t)

/-- The corresponding exact differentiated positive-color coefficient. -/
def emptyCountColorDerivativeTerm {r : ℕ} (x : Configuration r) (t : ℝ)
    (u : Fin (r+2) → ℂ) (ξ : ℝ) (j : ℕ) : ℂ :=
  (exp ξ : ℂ)^j * MvPolynomial.eval₂Hom Complex.ofRealHom u (mixedColorDerivative x j t)

theorem emptyCountColorTerm_shift {r : ℕ} (x : Configuration r) (t : ℝ)
    (u : Fin (r+2) → ℂ) (ξ τ : ℝ) (j : ℕ) :
    ‖emptyCountColorTerm x t u ξ j‖ =
      exp (-τ*j) * ‖emptyCountColorTerm x t u (ξ+τ) j‖ := by
  simp only [emptyCountColorTerm,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (exp_pos _),← exp_nat_mul]
  rw [← mul_assoc,← exp_add]
  congr 2
  ring

theorem emptyCountColorDerivativeTerm_shift {r : ℕ} (x : Configuration r) (t : ℝ)
    (u : Fin (r+2) → ℂ) (ξ τ : ℝ) (j : ℕ) :
    ‖emptyCountColorDerivativeTerm x t u ξ j‖ =
      exp (-τ*j) * ‖emptyCountColorDerivativeTerm x t u (ξ+τ) j‖ := by
  simp only [emptyCountColorDerivativeTerm,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (exp_pos _),← exp_nat_mul]
  rw [← mul_assoc,← exp_add]
  congr 2
  ring

private theorem tsum_norm_colorLog_le {r d : ℕ} (u : Fin (r+2) → ℂ) (ξ γ : ℝ)
    (hγ : 0 < γ)
    (h : ∀ i : PositiveAlphabet r d, exp ξ*positiveWeight (fun k => ‖u k‖) i ≤ 1-γ) :
    let Q := evalCountSeries u (exp ξ) (PowerSeries.logOf (colors r d))
    (∑' j : ℕ, ‖coeff j Q‖) ≤ (Fintype.card (PositiveAlphabet r d):ℝ)/γ := by
  dsimp only
  let z : ℂ := exp ξ
  let Q := evalCountSeries u z (PowerSeries.logOf (colors r d))
  let W (i : PositiveAlphabet r d) := ‖z*positiveWeight u i‖
  have hW (i : PositiveAlphabet r d) : W i ≤ 1-γ := by
    simpa only [W,z,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
      positiveWeight,norm_prod,norm_pow] using h i
  have hconv (i : PositiveAlphabet r d) : W i < 1 := (hW i).trans_lt (by linarith)
  have hG (i : PositiveAlphabet r d) : Summable (fun j : ℕ => W i ^ j) :=
    summable_geometric_of_lt_one (norm_nonneg _) (hconv i)
  have hQ := (eval_logOf_colors_hasSum u z hconv).1
  have hD (j : ℕ) : ‖coeff j Q‖ ≤ ∑ i : PositiveAlphabet r d, W i^j := by
    cases j with
    | zero =>
      dsimp only [Q]
      rw [coeff_evalCountSeries,coeff_zero_eq_constantCoeff_apply,
        PowerSeries.constantCoeff_logOf (logOf_colors_constantCoeff r d)]
      simp
    | succ j =>
      dsimp only [Q]
      rw [coeff_evalCountSeries,coeff_logOf_colors_eval,mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [mul_div_assoc',← mul_pow,norm_div,norm_pow]
      have hden : 1 ≤ ‖(j:ℂ)+1‖ := by norm_cast; omega
      exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one hden).trans_eq (div_one _)
  calc
    _ ≤ ∑' j : ℕ, ∑ i : PositiveAlphabet r d, W i^j :=
      hQ.tsum_le_tsum hD (summable_sum fun i _ => hG i)
    _ = ∑ i : PositiveAlphabet r d, (1-W i)⁻¹ := by
      rw [Summable.tsum_finsetSum (fun i _ => hG i)]
      exact sum_congr rfl fun i _ => tsum_geometric_of_lt_one (norm_nonneg _) (hconv i)
    _ ≤ ∑ _i : PositiveAlphabet r d, γ⁻¹ := by
      exact sum_le_sum fun i _ => inv_anti₀ hγ (by linarith only [hW i])
    _ = _ := by simp [div_eq_mul_inv]

private theorem absolute_convolution_le {P Q : PowerSeries ℂ}
    (hP : Summable fun j => ‖coeff j P‖) (hQ : Summable fun j => ‖coeff j Q‖) :
    (∑' j, ‖coeff j (P*Q)‖) ≤ (∑' j, ‖coeff j P‖)*(∑' j, ‖coeff j Q‖) := by
  let f (j : ℕ) := ‖coeff j P‖
  let g (j : ℕ) := ‖coeff j Q‖
  have hf : Summable fun j => ‖f j‖ := by simpa only [f,norm_norm] using hP
  have hg : Summable fun j => ‖g j‖ := by simpa only [g,norm_norm] using hQ
  change _ ≤ (∑' j, f j)*(∑' j, g j)
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg]
  refine (summable_norm_coeff_mul hP hQ).tsum_le_tsum ?_
    (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).of_norm
  intro j
  rw [coeff_mul]
  simpa only [f,g,norm_mul] using
    norm_sum_le (HasAntidiagonal.antidiagonal j) (fun i => coeff i.1 P * coeff i.2 Q)

/-- The absolute coefficient sum is bounded by the real partition function.
For the derivative the bound includes the absolute logarithmic series. -/
theorem emptyCountColor_absoluteSummable {r : ℕ} (x : Configuration r) (t : ℝ)
    (u : Fin (r+2) → ℂ) (ξ γ : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (hγ : 0 < γ)
    (h₀ : ∀ i : PositiveAlphabet r x.a, exp ξ*positiveWeight (fun k => ‖u k‖) i ≤ 1-γ)
    (h₁ : ∀ i : PositiveAlphabet r x.b, exp ξ*positiveWeight (fun k => ‖u k‖) i ≤ 1-γ) :
    let K := mixedColorPressure x t (fun k => ‖u k‖) ξ
    let C := (Fintype.card (PositiveAlphabet r x.a) : ℝ) + Fintype.card (PositiveAlphabet r x.b)
    (Summable (fun j => ‖emptyCountColorTerm x t u ξ j‖) ∧
      (∑' j, ‖emptyCountColorTerm x t u ξ j‖) ≤ exp K) ∧
    (Summable (fun j => ‖emptyCountColorDerivativeTerm x t u ξ j‖) ∧
      (∑' j, ‖emptyCountColorDerivativeTerm x t u ξ j‖) ≤ exp K*(C/γ)) := by
  dsimp only
  let z : ℂ := exp ξ
  let E := evalCountSeries u z
  let P := (PowerSeries.binomialSeries ℝ (1-t)).subst (colors r x.a-1)
  let Q := (PowerSeries.binomialSeries ℝ t).subst (colors r x.b-1)
  let La := PowerSeries.logOf (colors r x.a)
  let Lb := PowerSeries.logOf (colors r x.b)
  let F := E (P*Q)
  let G := E Lb - E La
  let K := mixedColorPressure x t (fun k => ‖u k‖) ξ
  have hconv {d : ℕ} (hd : ∀ i : PositiveAlphabet r d,
      exp ξ*positiveWeight (fun k => ‖u k‖) i ≤ 1-γ) (i : PositiveAlphabet r d) :
      ‖z*positiveWeight u i‖ < 1 := by
    simp only [z,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),
      positiveWeight,norm_prod,norm_pow]
    exact (hd i).trans_lt (by linarith)
  have hF (j : ℕ) : coeff j F = emptyCountColorTerm x t u ξ j := by
    dsimp only [F,E]
    rw [coeff_evalCountSeries]
    congr 1
    exact congrArg (MvPolynomial.eval₂Hom Complex.ofRealHom u)
      (coeff_fractionalPair_eq_subst (r:=r) (a:=x.a) (b:=x.b) j t).symm
  have hFG (j : ℕ) : coeff j (F*G) = emptyCountColorDerivativeTerm x t u ξ j := by
    dsimp only [F,G]
    rw [← map_sub,← map_mul]
    dsimp only [E]
    rw [coeff_evalCountSeries]
    rfl
  have hFin (S : Finset ℕ) : (∑ j ∈ S, ‖coeff j F‖) ≤ exp K := by
    simp only [hF,emptyCountColorTerm,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (exp_pos _),← exp_nat_mul,mul_comm (↑_ : ℝ) ξ]
    exact sum_norm_mixedColorCoeff_le x u t ht ht' ξ S
      (fun i => (h₀ i).trans_lt (by linarith)) (fun i => (h₁ i).trans_lt (by linarith))
  have hS : Summable (fun j => ‖coeff j F‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hFin
  have hKF : (∑' j, ‖coeff j F‖) ≤ exp K := hS.tsum_le_of_sum_le hFin
  refine ⟨⟨by simpa only [hF] using hS,by simpa only [hF] using hKF⟩,?_⟩
  have hA := (eval_logOf_colors_hasSum u z (hconv h₀)).1
  have hB := (eval_logOf_colors_hasSum u z (hconv h₁)).1
  have hD : Summable (fun j => ‖coeff j G‖) :=
    (hB.add hA).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
      simp only [G,map_sub]
      exact norm_sub_le _ _)
  have hKG : (∑' j, ‖coeff j G‖) ≤
      ((Fintype.card (PositiveAlphabet r x.a):ℝ) + Fintype.card (PositiveAlphabet r x.b))/γ := by
    refine (hD.tsum_le_tsum (fun j => ?_) (hB.add hA)).trans ?_
    · simp only [G,map_sub]
      exact norm_sub_le _ _
    · rw [hB.tsum_add hA,add_div,add_comm]
      exact add_le_add (tsum_norm_colorLog_le u ξ γ hγ h₀) (tsum_norm_colorLog_le u ξ γ hγ h₁)
  refine ⟨by simpa only [hFG] using summable_norm_coeff_mul hS hD,?_⟩
  simp_rw [← hFG]
  exact (absolute_convolution_le hS hD).trans
    (mul_le_mul hKF hKG (tsum_nonneg fun _ => norm_nonneg _) (exp_pos _).le)

end
end Foulkes.FixedScale.Transition
