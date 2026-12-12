import Foulkes.FixedScale.BinaryLocalGaussianIntegral

open Set MeasureTheory

namespace Foulkes.FixedScale

/-- Uniform upper bound for any Gaussian absolute moment on a
symmetric interval, in the original angular coordinates. -/
theorem binaryGaussian_moment_upper (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V H : ℝ}, 0 < V → 0 ≤ H →
      (∫ θ in -H..H, |θ| ^ p*Real.exp (-(V*θ^2/2))) ≤ C/(Real.sqrt V)^(p+1) := by
  let g (t : ℝ) := |t| ^ p*binaryNormalizedGaussian t
  have hg₀ (t : ℝ) : 0 ≤ g t := by unfold g binaryNormalizedGaussian; positivity
  have hg : Integrable g := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq (b := (1/2 : ℝ)) (s := (p : ℝ))
      (by norm_num) (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg p))).norm
    change Integrable (fun t : ℝ ↦ |t| ^ p*Real.exp (-(1/2 : ℝ)*t^2))
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg (Real.exp_pos _).le] using h
  let C := 1+∫ t : ℝ, g t
  have hIntegral : 0 ≤ ∫ t : ℝ, g t := integral_nonneg hg₀
  refine ⟨C,by unfold C; linarith only [hIntegral],?_⟩
  intro V H hV hH
  let ρ := 1/Real.sqrt V
  let T := H/ρ
  have hs := Real.sqrt_pos.mpr hV
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hT : 0 ≤ T := by unfold T; positivity
  have hTρ : T*ρ = H := div_mul_cancel₀ H hρ.ne'
  have hnegTρ : (-T)*ρ = -H := by rw [neg_mul,hTρ]
  have hρ₂ : ρ^2 = 1/V := by unfold ρ; rw [div_pow,one_pow,Real.sq_sqrt hV.le]
  let f (θ : ℝ) := |θ| ^ p*Real.exp (-(V*θ^2/2))
  have hf (t : ℝ) : f (t*ρ) = ρ^p*g t := by
    unfold f g binaryNormalizedGaussian
    have hGauss : Real.exp (-(V*(t*ρ)^2/2)) = Real.exp (-(1/2 : ℝ)*t^2) := by
      congr 1
      rw [mul_pow,hρ₂]
      field_simp [hV.ne']
    rw [hGauss,abs_mul,abs_of_nonneg hρ.le,mul_pow]
    ring
  have hI := intervalIntegral.smul_integral_comp_mul_right (a := -T) (b := T) f ρ
  rw [hnegTρ,hTρ] at hI
  simp only [hf,smul_eq_mul,intervalIntegral.integral_const_mul] at hI
  change (∫ θ in -H..H, f θ) ≤ _
  rw [← hI,← mul_assoc]
  have hG : (∫ t in -T..T, g t) ≤ C := by
    rw [intervalIntegral.integral_of_le (neg_le_self hT)]
    exact (setIntegral_le_integral hg (Filter.Eventually.of_forall hg₀)).trans (by unfold C; linarith)
  calc
    _ ≤ ρ*ρ^p*C := mul_le_mul_of_nonneg_left hG (by positivity)
    _ = _ := by
      rw [← pow_succ' ρ p,show ρ^(p+1) = 1/(Real.sqrt V)^(p+1) by unfold ρ; rw [div_pow,one_pow],
        mul_comm,mul_one_div]

/-- The contour error with one constant and one linear angular term
has the positive-saddle upper scale β V⁻¹ᐟ². -/
theorem binaryPositiveSaddleIntegral_upper (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V β H N : ℝ} {f : ℝ → ℝ},
      0 < V → 0 ≤ β → 0 ≤ H → 0 ≤ N → 1/Real.sqrt V ≤ R*β →
      IntervalIntegrable f volume (-H) H →
      (∀ θ ∈ Icc (-H) H, |f θ| ≤ N*(β+|θ|)*Real.exp (-(V*θ^2/2))) →
      |∫ θ in -H..H, f θ| ≤ C*N*β/Real.sqrt V := by
  obtain ⟨C₀,hC₀,h₀⟩ := binaryGaussian_moment_upper 0
  obtain ⟨C₁,hC₁,h₁⟩ := binaryGaussian_moment_upper 1
  refine ⟨C₀+R*C₁,by positivity,?_⟩
  intro V β H N f hV hβ hH hN hRβ hf hBound
  let g (θ : ℝ) := Real.exp (-(V*θ^2/2))
  have hg : Continuous g := by unfold g; fun_prop
  have hg₁ : Continuous (fun θ : ℝ ↦ |θ| * g θ) := continuous_abs.mul hg
  have hB (θ : ℝ) (hθ : θ ∈ Icc (-H) H) : |f θ| ≤ N*(β*g θ+|θ| * g θ) :=
    (hBound θ hθ).trans_eq (by unfold g; ring)
  have hI : IntervalIntegrable (fun θ : ℝ ↦ N*(β*g θ+|θ| * g θ)) volume (-H) H :=
    (continuous_const.mul ((continuous_const.mul hg).add hg₁)).intervalIntegrable _ _
  have hxy : -H ≤ H := neg_le_self hH
  have hh := intervalIntegral.integral_mono_on hxy hf.abs hI hB
  have hI₀ : IntervalIntegrable (fun θ : ℝ ↦ β*g θ) volume (-H) H :=
    (continuous_const.mul hg).intervalIntegrable _ _
  have hI₁ : IntervalIntegrable (fun θ : ℝ ↦ |θ| * g θ) volume (-H) H :=
    hg₁.intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hI₀ hI₁,
    intervalIntegral.integral_const_mul] at hh
  have hG₀ : (∫ θ in -H..H, g θ) ≤ C₀/Real.sqrt V := by
    simpa only [pow_zero,one_mul,Nat.zero_add,pow_one,g] using h₀ hV hH
  have hG₁ : (∫ θ in -H..H, |θ| * g θ) ≤ C₁/(Real.sqrt V)^2 := by
    simpa only [pow_one,g] using h₁ hV hH
  have hG₁' : (∫ θ in -H..H, |θ| * g θ) ≤ C₁*(R*β)/Real.sqrt V := by
    refine hG₁.trans ?_
    have h := mul_le_mul_of_nonneg_left hRβ hC₁.le
    have hs := Real.sqrt_pos.mpr hV
    calc
      _ = (C₁*(1/Real.sqrt V))/Real.sqrt V := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right h hs.le
  refine ((intervalIntegral.abs_integral_le_integral_abs hxy).trans hh).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hG₀ hβ) hG₁') hN).trans_eq ?_
  ring

/-- A quadratic angular majorant integrates at the zero-tilt scale
u V⁻³ᐟ². -/
theorem binaryZeroSaddleIntegral_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ {V H u N : ℝ} {f : ℝ → ℝ},
      0 < V → 0 ≤ H → 0 ≤ N → 0 ≤ u → IntervalIntegrable f volume (-H) H →
      (∀ θ ∈ Icc (-H) H, |f θ| ≤ N*u*θ^2*Real.exp (-(V*θ^2/2))) →
      |∫ θ in -H..H, f θ| ≤ C*N*u/(Real.sqrt V)^3 := by
  obtain ⟨C,hC,h⟩ := binaryGaussian_moment_upper 2
  refine ⟨C,hC,?_⟩
  intro V H u N f hV hH hN hu hf hBound
  let g (θ : ℝ) := θ^2*Real.exp (-(V*θ^2/2))
  have hg : Continuous g := by unfold g; fun_prop
  have hI : IntervalIntegrable (fun θ : ℝ ↦ (N*u)*g θ) volume (-H) H :=
    (continuous_const.mul hg).intervalIntegrable _ _
  have hB (θ : ℝ) (hθ : θ ∈ Icc (-H) H) : |f θ| ≤ (N*u)*g θ :=
    (hBound θ hθ).trans_eq (by unfold g; ring)
  have hxy : -H ≤ H := neg_le_self hH
  have hh := intervalIntegral.integral_mono_on hxy hf.abs hI hB
  rw [intervalIntegral.integral_const_mul] at hh
  have hg' : (∫ θ in -H..H, g θ) ≤ C/(Real.sqrt V)^3 := by
    simpa only [sq_abs,g] using h hV hH
  exact ((intervalIntegral.abs_integral_le_integral_abs hxy).trans hh).trans
    ((mul_le_mul_of_nonneg_left hg' (mul_nonneg hN hu)).trans_eq (by ring))

end Foulkes.FixedScale
