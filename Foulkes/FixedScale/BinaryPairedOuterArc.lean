import Foulkes.FixedScale.BinaryPrincipalLocal

open Set MeasureTheory
open scoped BigOperators

namespace Foulkes.FixedScale

/-- The actual binary head with common positive-color indices has
the same outer-arc decay as its zero-color Gaussian block. -/
theorem binaryCommonHeadValue_outerArc {A B b δ : ℝ} (hA : 0 < A) (hB : 0 ≤ B)
    (hb : 0 < b) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧
      ∀ {K d n : ℕ} {m : Fin K → ℕ} {rows : BinarySmallShapes K} {M β θ : ℝ},
      4 ≤ M → 0 ≤ β → β*M ≤ B → |θ| ≤ Real.pi → 0 < d →
      let q := n-∑ v, m v
      0 < q → M ≤ (d+q : ℕ) → δ*(d+q : ℕ) ≤ (q : ℝ) →
      (q : ℝ) ≤ (1-δ)*(d+q : ℕ) → ((d+q : ℕ) ≤ A*M ∨ b ≤ β*M) →
      ‖binaryCommonHeadValue d n m rows β θ‖ ≤ C*Real.sqrt M*
        ‖binaryCommonHeadValue d n m rows β 0‖*Real.exp (-k*M*(min 1 (M*|θ|))^2) := by
  obtain ⟨C,k,hC,hk,h⟩ := binaryGroupedSchur_outerArc hA hB hb hδ hδ₁
  refine ⟨C,k,hC,hk,?_⟩
  intro K d n m rows M β θ hM hβ hβB hθ hd q hq hdq hmn hmx hreg
  exact h hM hβ hβB hθ hd hq hdq hmn hmx hreg
    (fun v : Fin d ↦ v.succ.val) (binaryExtendShapes d rows)

private theorem binaryWeylAmplitude_norm_le (β θ : ℝ) (hβ : 0 ≤ β) :
    ‖2*Complex.sinh (binaryVerticalPoint β θ/2)‖ ≤ 2*Real.exp (β/2) := by
  rw [Complex.sinh,show ∀ z : ℂ, 2*(z/2)=z by intro z; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re]
  have hR : (binaryVerticalPoint β θ/2).re = β/2 := by
    simp [binaryVerticalPoint,Complex.mul_re]
  rw [hR]
  have h := Real.exp_le_exp.mpr (show -(β/2) ≤ β/2 by linarith only [hβ])
  linarith only [h]

/-- A pointwise outer-arc modulus bound on both head factors controls
the actual paired inversion integrand including its Weyl amplitude. -/
theorem binaryPairedRealIntegrand_outer_bound {K a b : ℕ} {m : Fin K → ℕ}
    {rows : BinarySmallShapes K} {β θ u B₀ : ℝ} (hβ : 0 ≤ β)
    (hQ : ‖binaryCommonHeadValue a b m rows β θ‖ ≤
      B₀*‖binaryCommonHeadValue a b m rows β 0‖)
    (hF : ‖binaryCommonHeadValue b a m rows β θ‖ ≤
      B₀*‖binaryCommonHeadValue b a m rows β 0‖) :
    |binaryPairedRealIntegrand a b m rows u β θ| ≤
      2*Real.exp (β/2)*B₀*(‖binaryCommonHeadValue a b m rows β 0‖+
        ‖binaryCommonHeadValue b a m rows β 0‖)*Real.exp (-(u*β)) := by
  unfold binaryPairedRealIntegrand
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
  have hre : (binaryVerticalPoint β θ).re = β := by simp [binaryVerticalPoint,Complex.mul_re]
  rw [hre,neg_mul]
  have hΔ : ‖binaryCommonHeadValue a b m rows β θ-binaryCommonHeadValue b a m rows β θ‖ ≤
      B₀*(‖binaryCommonHeadValue a b m rows β 0‖+‖binaryCommonHeadValue b a m rows β 0‖) :=
    (norm_sub_le _ _).trans ((add_le_add hQ hF).trans_eq (by ring))
  have h := mul_le_mul (binaryWeylAmplitude_norm_le β θ hβ) hΔ (norm_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq (by ring)

/-- A uniform bound on the two outer intervals controls the difference
between the exact real contour integral and its restriction to the inner arc. -/
theorem binaryPairedIntegral_inner_sub_lower {K a b : ℕ} (m : Fin K → ℕ)
    (rows : BinarySmallShapes K) (β u H E : ℝ) (hH : 0 ≤ H) (hHπ : H ≤ Real.pi)
    (hE : ∀ θ, H ≤ |θ| → |θ| ≤ Real.pi → |binaryPairedRealIntegrand a b m rows u β θ| ≤ E) :
    (∫ θ in -H..H, binaryPairedRealIntegrand a b m rows u β θ)-2*(Real.pi-H)*E ≤
      (binaryPairedContourIntegral a b m rows u β).re*(2*Real.pi) := by
  let f := binaryPairedRealIntegrand a b m rows u β
  have hC : Continuous f := continuous_binaryPairedRealIntegrand a b m rows u β
  have hm (x y : ℝ) (hxy : x ≤ y) (hB : ∀ θ ∈ Icc x y, |f θ| ≤ E) :
      -(y-x)*E ≤ ∫ θ in x..y, f θ := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hxy (intervalIntegrable_const (c := -E))
      (hC.intervalIntegrable x y) (fun t ht ↦ (abs_le.mp (hB t ht)).1)
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    linarith only [h]
  have hLeft := hm (-Real.pi) (-H) (neg_le_neg hHπ) (fun θ hθ ↦ by
    have he : |θ| = -θ := abs_of_nonpos (hθ.2.trans (neg_nonpos.mpr hH))
    exact hE θ (by rw [he]; linarith only [hθ.2]) (by rw [he]; linarith only [hθ.1]))
  have hRight := hm H Real.pi hHπ (fun θ hθ ↦ by
    have he : |θ| = θ := abs_of_nonneg (hH.trans hθ.1)
    exact hE θ (by rw [he]; exact hθ.1) (by rw [he]; exact hθ.2))
  have hsplit : (∫ θ in -Real.pi..Real.pi, f θ) =
      (∫ θ in -Real.pi.. -H, f θ)+(∫ θ in -H..H, f θ)+(∫ θ in H..Real.pi, f θ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable _ _) (hC.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable _ _) (hC.intervalIntegrable _ _)]
  have hreal : (binaryPairedContourIntegral a b m rows u β).re*(2*Real.pi) = ∫ θ in -Real.pi..Real.pi, f θ := by
    unfold binaryPairedContourIntegral binaryContourIntegral
    let F (θ : ℝ) := 2*Complex.sinh (binaryVerticalPoint β θ/2)*
      (binaryCommonHeadValue a b m rows β θ-binaryCommonHeadValue b a m rows β θ)*
      Complex.exp (-(u : ℂ)*binaryVerticalPoint β θ)
    change (((2*Real.pi)⁻¹ : ℝ) • (∫ θ in -Real.pi..Real.pi, F θ)).re*(2*Real.pi) = _
    have hF : Continuous F := by
      have hQ : Continuous (binaryCommonHeadValue a b m rows β) := continuous_binaryGroupedHeadFactor _ _ _
      have hS : Continuous (binaryCommonHeadValue b a m rows β) := continuous_binaryGroupedHeadFactor _ _ _
      unfold F binaryVerticalPoint
      fun_prop
    have hRe : (∫ θ in -Real.pi..Real.pi, F θ).re = ∫ θ in -Real.pi..Real.pi, f θ :=
      (intervalIntegral.intervalIntegral_re (hF.intervalIntegrable _ _)).symm
    rw [Complex.smul_re,smul_eq_mul,hRe]
    change ((2*Real.pi)⁻¹*(∫ θ in -Real.pi..Real.pi, f θ))*(2*Real.pi) = _
    field_simp [Real.pi_ne_zero]
  rw [hreal,hsplit]
  linarith only [hLeft,hRight]

/-- The whole real inversion differs from the inner-arc value by a
bound on the two directed outer intervals. -/
theorem binaryPairedIntegral_outer_error {K a b : ℕ} (m : Fin K → ℕ)
    (rows : BinarySmallShapes K) (β u H E : ℝ) (hH : 0 ≤ H) (hHπ : H ≤ Real.pi)
    (hE : ∀ θ, H ≤ |θ| → |θ| ≤ Real.pi → |binaryPairedRealIntegrand a b m rows u β θ| ≤ E) :
    |(binaryPairedContourIntegral a b m rows u β).re*(2*Real.pi)-
      (∫ θ in -H..H, binaryPairedRealIntegrand a b m rows u β θ)| ≤ 2*(Real.pi-H)*E := by
  have h := binaryPairedIntegral_inner_sub_lower m rows β u H E hH hHπ hE
  have hNeg (θ : ℝ) : binaryPairedRealIntegrand b a m rows u β θ = -binaryPairedRealIntegrand a b m rows u β θ := by
    unfold binaryPairedRealIntegrand
    rw [← Complex.neg_re]
    congr 1
    ring
  have hE' : ∀ θ, H ≤ |θ| → |θ| ≤ Real.pi → |binaryPairedRealIntegrand b a m rows u β θ| ≤ E := by
    intro θ hθ hπ
    rw [hNeg,abs_neg]
    exact hE θ hθ hπ
  have h' := binaryPairedIntegral_inner_sub_lower m rows β u H E hH hHπ hE'
  simp_rw [hNeg,intervalIntegral.integral_neg,binaryPairedContourIntegral_eq_sub,Complex.sub_re] at h'
  rw [binaryPairedContourIntegral_eq_sub,Complex.sub_re] at h ⊢
  exact abs_le.mpr ⟨by linarith only [h],by linarith only [h']⟩

/-- At the standard logarithmic inner-arc cutoff, the outer
exponential is dominated by any prescribed inverse power. -/
theorem binaryOuterArc_decay_le_rpow {a M k N θ : ℝ} (ha : 1 ≤ a) (hM : 0 < M) (hk : 0 < k)
    (hMbig : N*Real.log a ≤ k*M) (hlog : N*Real.log a ≤ k*(Real.log a)^4)
    (hθ : (Real.log a)^2/(M*Real.sqrt M) ≤ |θ|) :
    Real.exp (-k*M*(min 1 (M*|θ|))^2) ≤ a^(-N) := by
  let H := (Real.log a)^2/(M*Real.sqrt M)
  have hH : 0 ≤ H := by unfold H; positivity
  have hsq : M*(M*H)^2 = (Real.log a)^4 := by
    unfold H
    have hm : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
    have he : M*((Real.log a)^2/(M*Real.sqrt M)) = (Real.log a)^2/Real.sqrt M := by field_simp
    rw [he,div_pow,Real.sq_sqrt hM.le]
    field_simp
  have hmin : M*(min 1 (M*H))^2 = min M ((Real.log a)^4) := by
    by_cases h : 1 ≤ M*H
    · rw [min_eq_left h,one_pow,mul_one,min_eq_left]
      rw [← hsq]
      exact (show M*(1 : ℝ)^2 ≤ M*(M*H)^2 from mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) h 2) hM.le).trans_eq' (by ring)
    · have h' : M*H ≤ 1 := le_of_not_ge h
      rw [min_eq_right h',hsq,min_eq_right]
      rw [← hsq]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hM.le hH) h' 2) hM.le).trans_eq (by ring)
  have hA : 0 < a := lt_of_lt_of_le (by norm_num) ha
  rw [Real.rpow_def_of_pos hA]
  apply Real.exp_le_exp.mpr
  have hθ' : M*(min 1 (M*H))^2 ≤ M*(min 1 (M*|θ|))^2 := by
    apply mul_le_mul_of_nonneg_left _ hM.le
    exact pow_le_pow_left₀ (le_min (by norm_num) (mul_nonneg hM.le hH))
      (min_le_min_left _ (mul_le_mul_of_nonneg_left hθ hM.le)) 2
  have hpower : N*Real.log a ≤ k*(M*(min 1 (M*H))^2) := by
    rw [hmin]
    by_cases h : M ≤ (Real.log a)^4
    · simpa only [min_eq_left h] using hMbig
    · simpa only [min_eq_right (le_of_not_ge h)] using hlog
  nlinarith only [hpower,mul_le_mul_of_nonneg_left hθ' hk.le]

end Foulkes.FixedScale
