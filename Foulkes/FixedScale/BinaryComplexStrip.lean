import Foulkes.FixedScale.BinaryLocalKernel

open Set Filter Topology MeasureTheory

namespace Foulkes.FixedScale

private theorem real_sinh_times_cos (z : ℂ) :
    (Complex.sinh z).re = Real.sinh z.re*Real.cos z.im := by
  rw [Complex.sinh, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl,
    Complex.div_ofReal_re, Complex.sub_re, Complex.exp_re, Complex.exp_re, Complex.neg_re,
    Complex.neg_im, Real.cos_neg, Real.sinh_eq]
  ring

private theorem real_cosh_times_sin (z : ℂ) :
    (Complex.sinh z).im = Real.cosh z.re*Real.sin z.im := by
  rw [Complex.sinh, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl,
    Complex.div_ofReal_im, Complex.sub_im, Complex.exp_im, Complex.exp_im, Complex.neg_re,
    Complex.neg_im, Real.sin_neg, Real.cosh_eq]
  ring

/-- The regularized hyperbolic sine stays in the right half-plane on
the narrow complex strip, uniformly along the full nonnegative axis. -/
theorem normalizedSinh_mem_slitPlane_half_strip {z : ℂ} (hx : 0 ≤ z.re)
    (hy : |z.im| < 1) : normalizedSinh z ∈ Complex.slitPlane := by
  by_cases hz : z = 0
  · simp [hz]
  apply Complex.mem_slitPlane_iff.mpr
  left
  have hc : 0 < Real.cos z.im :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hy).1,Real.two_le_pi],
      by linarith [(abs_lt.mp hy).2,Real.two_le_pi]⟩
  have hsin (hne : z.im ≠ 0) : 0 < z.im*Real.sin z.im := by
    rcases lt_or_gt_of_ne hne with hneg|hpos
    · exact mul_pos_of_neg_of_neg hneg (Real.sin_neg_of_neg_of_neg_pi_lt hneg
        (by linarith [(abs_lt.mp hy).1,Real.two_le_pi]))
    · exact mul_pos hpos (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [(abs_lt.mp hy).2,Real.two_le_pi]))
  have hsin₀ : 0 ≤ z.im*Real.sin z.im := by
    by_cases he : z.im = 0
    · simp [he]
    · exact (hsin he).le
  rw [normalizedSinh,ite_eq_right hz,Complex.div_re,real_sinh_times_cos,real_cosh_times_sin,← add_div]
  apply div_pos _ (Complex.normSq_pos.mpr hz)
  have hb : 0 ≤ Real.cosh z.re*Real.sin z.im*z.im := by
    rw [mul_assoc,mul_comm (Real.sin z.im) z.im]
    exact mul_nonneg (Real.cosh_pos _).le hsin₀
  rcases hx.eq_or_lt with hx₀ | hx₁
  · have hy₀ : z.im ≠ 0 := fun h ↦ hz (Complex.ext hx₀.symm h)
    rw [← hx₀,mul_zero,zero_add,mul_assoc,mul_comm (Real.sin z.im) z.im]
    exact mul_pos (Real.cosh_pos _) (hsin hy₀)
  · exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (Real.sinh_pos_iff.mpr hx₁) hc) hx₁) hb

theorem deriv_logNormalizedSinh_eq_coth_sub_inv {z : ℂ}
    (hRe : 0 < z.re) (hw : normalizedSinh z ∈ Complex.slitPlane) :
    deriv logNormalizedSinh z = Complex.cosh z/Complex.sinh z-z⁻¹ := by
  have hz : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hRe)
  have he (w : ℂ) : w*2/2=w := by ring
  have h := hasDerivAt_binaryLocalQuantumLog (z := 2) hz (by rwa [he])
  have hD := (Complex.hasDerivAt_log hz).add
    (((analyticAt_normalizedSinh z).clog hw).differentiableAt.hasDerivAt)
  have hf : binaryLocalQuantumLog 2 = fun w ↦ Complex.log w + logNormalizedSinh w := by
    funext w
    rw [binaryLocalQuantumLog,he]
  rw [hf,binaryLocalQuantumLogDeriv,ite_eq_right (by norm_num : (2 : ℂ) ≠ 0),he] at h
  have hh := h.unique hD
  norm_num at hh
  unfold logNormalizedSinh
  linear_combination -hh

private theorem coth_norm_le_three {z : ℂ} (hz : 1 ≤ z.re) :
    ‖Complex.cosh z/Complex.sinh z‖ ≤ 3 := by
  let q := Complex.exp (-2*z)
  have hq : ‖q‖ ≤ 1/2 := by
    have hr : Real.exp 2 ≥ 2 := (by norm_num : (2 : ℝ) ≤ 2+1).trans (Real.add_one_le_exp 2)
    have hh : Real.exp (-(2 : ℝ)) ≤ 1/2 := by
      rw [Real.exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hr
    have hq' : ‖q‖ = Real.exp (-2*z.re) := by
      simp [q, Complex.norm_exp, Complex.mul_re]
    rw [hq']
    exact (Real.exp_le_exp.mpr (by linarith only [hz])).trans hh
  have hden : 0 < ‖1-q‖ := by
    have hnorm := norm_sub_norm_le (1 : ℂ) q
    rw [norm_one] at hnorm
    linarith only [hq,hnorm]
  have hq₀ : (1 : ℂ)-q ≠ 0 := norm_pos_iff.mp hden
  have hExp : Complex.exp z*q = Complex.exp (-z) := by
    unfold q
    rw [← Complex.exp_add]
    congr 1
    ring
  have he : Complex.cosh z/Complex.sinh z = (1+q)/(1-q) := by
    rw [Complex.cosh,Complex.sinh, ← hExp, ← mul_one_sub, ← mul_one_add]
    field_simp [Complex.exp_ne_zero]
  rw [he,norm_div,div_le_iff₀ hden]
  have hsum := norm_add_le (1 : ℂ) q
  have hdiff := norm_sub_norm_le (1 : ℂ) q
  simp only [norm_one] at hsum hdiff
  linarith only [hq,hsum,hdiff]

/-- The first derivative is bounded far along the real axis. -/
theorem logNormalizedSinh_deriv_le_four_of_re_ge_one {z : ℂ}
    (hRe : 1 ≤ z.re) (hIm : |z.im| < 1) : ‖deriv logNormalizedSinh z‖ ≤ 4 := by
  have hpos : 0 < z.re := (by norm_num : (0 : ℝ) < 1).trans_le hRe
  rw [deriv_logNormalizedSinh_eq_coth_sub_inv hpos (normalizedSinh_mem_slitPlane_half_strip hpos.le hIm)]
  refine (norm_sub_le _ _).trans ?_
  have hnorm : 1 ≤ ‖z‖ := hRe.trans (Complex.re_le_norm z)
  have hn : ‖z⁻¹‖ ≤ 1 := by
    rw [norm_inv, inv_le_one₀ (by linarith : 0 < ‖z‖)]
    exact hnorm
  linarith only [coth_norm_le_three hRe,hn]

/-- A strip of fixed width supports one global Lipschitz bound for the
regularized logarithm along the entire nonnegative real axis. -/
theorem logNormalizedSinh_global_lipschitz :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ u v : ℂ, 0 ≤ u.re → |u.im| ≤ δ → 0 ≤ v.re → |v.im| ≤ δ →
        normalizedSinh u ≠ 0 ∧ normalizedSinh v ≠ 0 ∧
          ‖logNormalizedSinh v-logNormalizedSinh u‖ ≤ C*‖v-u‖ := by
  obtain ⟨δ₀,C₀,hδ₀,hC₀,h⟩ := logNormalizedSinh_derivatives_bounded 1
  let δ := min δ₀ (1/2)
  let C := max C₀ 4
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ₁ : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  refine ⟨δ,C,hδ,hC,?_⟩
  intro u v hu huδ hv hvδ
  let S : Set ℂ := (Complex.reCLM ⁻¹' Ici (0 : ℝ)) ∩
    (Complex.imCLM ⁻¹' Icc (-δ) δ)
  have hS : Convex ℝ S :=
    ((convex_Ici _).linear_preimage Complex.reCLM.toLinearMap).inter
      ((convex_Icc _ _).linear_preimage Complex.imCLM.toLinearMap)
  have hsl (z : ℂ) (hz : z ∈ S) : normalizedSinh z ∈ Complex.slitPlane :=
    normalizedSinh_mem_slitPlane_half_strip hz.1 ((abs_le.mpr hz.2).trans_lt hδ₁)
  have hb (z : ℂ) (hz : z ∈ S) : ‖deriv logNormalizedSinh z‖ ≤ C := by
    rcases le_total z.re 1 with ha|ha
    · exact ((h z hz.1 ha ((abs_le.mpr hz.2).trans (min_le_left _ _))).2.2.1).trans
        (le_max_left _ _)
    · exact (logNormalizedSinh_deriv_le_four_of_re_ge_one ha ((abs_le.mpr hz.2).trans_lt hδ₁)).trans
        (le_max_right _ _)
  have huS : u ∈ S := ⟨hu,abs_le.mp huδ⟩
  have hvS : v ∈ S := ⟨hv,abs_le.mp hvδ⟩
  refine ⟨Complex.slitPlane_ne_zero (hsl u huS), Complex.slitPlane_ne_zero (hsl v hvS),?_⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ ((analyticAt_normalizedSinh z).clog (hsl z hz)).differentiableAt)
    (fun z hz ↦ by rw [← norm_deriv_eq_norm_fderiv]; exact hb z hz) hS huS hvS

theorem binaryLocalKernel_relative_strip :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {x y : ℝ} {u v : ℂ}, 0 < x → x/2 ≤ y →
        0 ≤ u.re → |u.im| ≤ δ → 0 ≤ v.re → |v.im| ≤ δ →
        2*C*‖v-u‖ ≤ 1 →
        ‖binaryLocalKernel y v-binaryLocalKernel x u‖ ≤
          ‖binaryLocalKernel x u‖ * (6*(|y-x|/x)+16*C*‖v-u‖) := by
  obtain ⟨δ,C,hδ,hC,h⟩ := logNormalizedSinh_global_lipschitz
  refine ⟨δ,C,hδ,hC,?_⟩
  intro x y u v hx hxy hu huδ hv hvδ hs
  obtain ⟨hu₀,hv₀,he⟩ := h u v hu huδ hv hvδ
  exact binaryLocalKernel_relative_of_log_bound hC.le hx hxy hu₀ hv₀ he hs

noncomputable def realNormalizedSinh (x : ℝ) : ℝ := if x = 0 then 1 else Real.sinh x/x

theorem normalizedSinh_ofReal (x : ℝ) :
    normalizedSinh (x : ℂ) = (realNormalizedSinh x : ℂ) := by
  by_cases h : x = 0
  · simp [h,realNormalizedSinh]
  · rw [normalizedSinh,realNormalizedSinh,ite_eq_right (by exact_mod_cast h),ite_eq_right h]
    push_cast
    rfl

theorem realNormalizedSinh_pos {x : ℝ} (hx : 0 ≤ x) : 0 < realNormalizedSinh x := by
  rcases hx.eq_or_lt with he|he
  · simp [he.symm,realNormalizedSinh]
  · exact (by rw [realNormalizedSinh,ite_eq_right he.ne']; exact div_pos (Real.sinh_pos_iff.mpr he) he)

noncomputable def binaryRealKernel (β x : ℝ) : ℝ :=
  1/(x^2*realNormalizedSinh (x*β/2)^2)

theorem binaryLocalKernel_ofReal (β x : ℝ) :
    binaryLocalKernel x (((x*β/2 : ℝ) : ℂ)) = (binaryRealKernel β x : ℂ) := by
  rw [binaryLocalKernel, binaryRealKernel, normalizedSinh_ofReal]
  push_cast
  rfl

theorem binaryRealKernel_pos {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 < x) :
    0 < binaryRealKernel β x :=
  one_div_pos.mpr (mul_pos (pow_pos hx _) (pow_pos (realNormalizedSinh_pos (by positivity)) _))

noncomputable def binaryReferenceSlope (β a b : ℝ) : ℝ := ∫ x in a..b, binaryRealKernel β x

theorem continuousOn_binaryLocalKernel {z : ℂ} {a b t : ℝ} (ha : 0 < a+t)
    (hw : ∀ x ∈ Icc a b, normalizedSinh (((x+t : ℝ) : ℂ)*z/2) ≠ 0) :
    ContinuousOn (fun x ↦ binaryLocalKernel (x+t) (((x+t : ℝ) : ℂ)*z/2)) (Icc a b) := by
  have harg : Continuous (fun x : ℝ ↦ ((x+t : ℝ) : ℂ)*z/2) := by fun_prop
  have hsinh : Continuous normalizedSinh :=
    continuous_iff_continuousAt.mpr fun x ↦ (analyticAt_normalizedSinh x).continuousAt
  unfold binaryLocalKernel
  apply ContinuousOn.div continuousOn_const
  · exact (((Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).pow 2).mul
      ((hsinh.comp harg).pow 2)).continuousOn
  · intro x hx
    have h0 : 0 < x+t := by linarith only [ha,hx.1]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h0.ne')) (pow_ne_zero _ (hw x hx))

theorem continuousOn_binaryRealKernel {β a b : ℝ} (hβ : 0 ≤ β) (ha : 0 < a) :
    ContinuousOn (binaryRealKernel β) (Icc a b) := by
  have he (x : ℝ) : (((x+0 : ℝ) : ℂ)*(β : ℂ)/2) = ((x*β/2 : ℝ) : ℂ) := by
    push_cast
    ring
  have h := continuousOn_binaryLocalKernel (a := a) (b := b) (t := 0) (z := β) (by simpa using ha)
    (fun x hx ↦ by
      rw [he]
      exact Complex.slitPlane_ne_zero (normalizedSinh_mem_slitPlane_ofReal (x*β/2)
        (by have hh := ha.trans_le hx.1; positivity)))
  have h' : ContinuousOn (fun x ↦ (binaryLocalKernel (x+0) (((x+0 : ℝ) : ℂ)*(β : ℂ)/2)).re) (Icc a b) :=
    Complex.continuous_re.comp_continuousOn h
  have heq : (fun x ↦ (binaryLocalKernel (x+0) (((x+0 : ℝ) : ℂ)*(β : ℂ)/2)).re) =
      binaryRealKernel β := by
    funext x
    rw [he,add_zero,binaryLocalKernel_ofReal,Complex.ofReal_re]
  exact heq ▸ h'

/-- The shift slope deviates from its real reference by a factor
controlled by the shift and imaginary displacement, uniformly even
when the real tilt times the degree grows. -/
theorem binaryLocalShiftLogDeriv_relative_strip :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ {a b β θ K H t : ℝ}, 0 < a → a ≤ b → 0 ≤ β → 0 ≤ K →
        K ≤ a/2 → b+K ≤ H → |t| ≤ K → H*|θ| ≤ η →
        C*(β*K+H*|θ|) ≤ 1 →
        ‖binaryLocalShiftLogDeriv (binaryVerticalPoint β θ) a b t +
          (binaryReferenceSlope β a b : ℂ)‖ ≤
          (6*(K/a)+8*C*(β*K+H*|θ|))*binaryReferenceSlope β a b := by
  obtain ⟨δ,C,hδ,hC,hrel⟩ := binaryLocalKernel_relative_strip
  let η := min δ 1
  refine ⟨η,C,lt_min hδ (by norm_num),hC,?_⟩
  intro a b β θ K H t ha hab hβ hK hKa hH ht hθ hsmall
  let z := binaryVerticalPoint β θ
  let E := 6*(K/a)+8*C*(β*K+H*|θ|)
  have ht' := abs_le.mp ht
  have hat : 0 < a+t := by linarith
  have harg (x : ℝ) (hx : x ∈ Icc a b) :
      0 ≤ (((x+t : ℝ) : ℂ)*z/2).re ∧
        |(((x+t : ℝ) : ℂ)*z/2).im| ≤ δ ∧ |(((x+t : ℝ) : ℂ)*z/2).im| < 1 := by
    have hx₀ : 0 < x+t := by linarith only [hat,hx.1]
    have hxH : x+t ≤ H := by linarith only [hH,hx.2,ht'.2]
    have hre : ((((x+t : ℝ) : ℂ)*z/2)).re = (x+t)*β/2 := by
      simp [z,binaryVerticalPoint,Complex.mul_re,Complex.mul_im]
    have him : ((((x+t : ℝ) : ℂ)*z/2)).im = (x+t)*θ/2 := by
      simp [z,binaryVerticalPoint,Complex.mul_re,Complex.mul_im]
    rw [hre,him,abs_div,abs_mul,abs_of_pos hx₀,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hm : (x+t)*|θ| ≤ H*|θ| := mul_le_mul_of_nonneg_right hxH (abs_nonneg _)
    have hη₁ : η ≤ δ := min_le_left _ _
    have hη₂ : η ≤ 1 := min_le_right _ _
    exact ⟨by positivity,by linarith only [hm,hθ,hη₁,hδ],by linarith only [hm,hθ,hη₂]⟩
  have hw (x : ℝ) (hx : x ∈ Icc a b) : normalizedSinh (((x+t : ℝ) : ℂ)*z/2) ≠ 0 :=
    Complex.slitPlane_ne_zero (normalizedSinh_mem_slitPlane_half_strip (harg x hx).1 (harg x hx).2.2)
  have hpoint (x : ℝ) (hx : x ∈ Icc a b) :
      ‖binaryLocalKernel (x+t) (((x+t : ℝ) : ℂ)*z/2) -
        (binaryRealKernel β x : ℂ)‖ ≤ E*binaryRealKernel β x := by
    let u : ℂ := ((x*β/2 : ℝ) : ℂ)
    let v : ℂ := ((x+t : ℝ) : ℂ)*z/2
    have hx₀ : 0 < x := ha.trans_le hx.1
    have hxhalf : x/2 ≤ x+t := by linarith only [hKa,ht'.1,hx.1]
    have hxH : x+t ≤ H := by linarith only [hH,hx.2,ht'.2]
    have huv : ‖v-u‖ ≤ (β*K+H*|θ|)/2 := by
      have he : v-u = ((t*β/2 : ℝ) : ℂ)+((((x+t)*θ/2 : ℝ) : ℂ))*Complex.I := by
        dsimp [u,v,z,binaryVerticalPoint]
        push_cast
        ring
      rw [he]
      have hh := norm_add_le ((t*β/2 : ℝ) : ℂ) ((((x+t)*θ/2 : ℝ) : ℂ)*Complex.I)
      simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,
        abs_of_nonneg hβ,abs_of_nonneg (show 0 ≤ x+t by linarith),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
      linarith only [hh,mul_le_mul_of_nonneg_right ht hβ,mul_le_mul_of_nonneg_right hxH (abs_nonneg θ)]
    have hu₀ : 0 ≤ u.re := by dsimp [u]; positivity
    have huδ : |u.im| ≤ δ := by simp [u,hδ.le]
    have hv₀ : 0 ≤ v.re := (harg x hx).1
    have hvδ : |v.im| ≤ δ := (harg x hx).2.1
    have hsmall' : 2*C*‖v-u‖ ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_left huv (by positivity : 0 ≤ 2*C)
      linarith only [hh,hsmall]
    have h := hrel hx₀ hxhalf hu₀ huδ hv₀ hvδ hsmall'
    change _ ≤ ‖binaryLocalKernel x (((x*β/2 : ℝ) : ℂ))‖ * _ at h
    have hre := binaryLocalKernel_ofReal β x
    rw [hre,Complex.norm_of_nonneg (binaryRealKernel_pos hβ hx₀).le] at h
    have hdiv : |(x+t)-x|/x ≤ K/a := by
      rw [show x+t-x=t by ring]
      exact (div_le_div_of_nonneg_right ht hx₀.le).trans
        (div_le_div_of_nonneg_left hK ha hx.1)
    have hE : 6*(|(x+t)-x|/x)+16*C*‖v-u‖ ≤ E := by
      dsimp [E]
      linarith only [hdiv,mul_le_mul_of_nonneg_left huv (by positivity : 0 ≤ 16*C)]
    exact h.trans ((mul_le_mul_of_nonneg_left hE (binaryRealKernel_pos hβ hx₀).le).trans_eq (mul_comm _ _))
  rw [binaryLocalShiftLogDeriv_eq_kernel_integral hab hat hw]
  unfold binaryReferenceSlope
  rw [← intervalIntegral.integral_ofReal]
  have hA : IntervalIntegrable (fun x ↦ binaryLocalKernel (x+t) (((x+t : ℝ) : ℂ)*z/2)) volume a b :=
    (continuousOn_binaryLocalKernel hat hw).intervalIntegrable_of_Icc hab
  have hR : IntervalIntegrable (binaryRealKernel β) volume a b :=
    (continuousOn_binaryRealKernel hβ ha).intervalIntegrable_of_Icc hab
  have hB : IntervalIntegrable (fun x ↦ (binaryRealKernel β x : ℂ)) volume a b :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_binaryRealKernel hβ ha)).intervalIntegrable_of_Icc hab
  have hAn : IntervalIntegrable (fun x ↦ -binaryLocalKernel (x+t) (((x+t : ℝ) : ℂ)*z/2)) volume a b :=
    hA.neg
  rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_add hAn hB]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab ((hAn.add hB).norm) (hR.const_mul E)
  intro x hx
  rw [show -binaryLocalKernel (x+t) (((x+t : ℝ) : ℂ)*z/2)+(binaryRealKernel β x : ℂ) =
    -(binaryLocalKernel (x+t) (((x+t : ℝ) : ℂ)*z/2)-(binaryRealKernel β x : ℂ)) by ring, norm_neg]
  exact hpoint x hx

end Foulkes.FixedScale
