import Foulkes.FixedScale.BinaryHookSpecialization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv

open Set Filter Topology

namespace Foulkes.FixedScale

/-- The regularized reciprocal-square kernel in the local log ratio. -/
noncomputable def binaryLocalKernel (x : ℝ) (w : ℂ) : ℂ :=
  1/((x : ℂ)^2*normalizedSinh w^2)

private theorem logNormalizedSinh_lipschitz_region (B : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ u v : ℂ, 0 ≤ u.re → u.re ≤ B → |u.im| ≤ δ →
        0 ≤ v.re → v.re ≤ B → |v.im| ≤ δ →
        normalizedSinh u ≠ 0 ∧ normalizedSinh v ≠ 0 ∧
        ‖logNormalizedSinh v-logNormalizedSinh u‖ ≤ C*‖v-u‖ := by
  obtain ⟨δ,C,hδ,hC,h⟩ := logNormalizedSinh_derivatives_bounded B
  refine ⟨δ,C,hδ,hC,?_⟩
  intro u v hu₀ huB huδ hv₀ hvB hvδ
  let S : Set ℂ := (Complex.reCLM ⁻¹' Icc (0 : ℝ) B) ∩
    (Complex.imCLM ⁻¹' Icc (-δ) δ)
  have hS : Convex ℝ S :=
    ((convex_Icc _ _).linear_preimage Complex.reCLM.toLinearMap).inter
      ((convex_Icc _ _).linear_preimage Complex.imCLM.toLinearMap)
  have huS : u ∈ S := ⟨⟨hu₀,huB⟩,abs_le.mp huδ⟩
  have hvS : v ∈ S := ⟨⟨hv₀,hvB⟩,abs_le.mp hvδ⟩
  have hA (w : ℂ) (hw : w ∈ S) :
      AnalyticAt ℂ logNormalizedSinh w ∧ ‖deriv logNormalizedSinh w‖ ≤ C := by
    have hw' : (0 ≤ w.re ∧ w.re ≤ B) ∧ (-δ ≤ w.im ∧ w.im ≤ δ) := hw
    have hh := h w hw'.1.1 hw'.1.2 (abs_le.mpr hw'.2)
    exact ⟨hh.2.1,hh.2.2.1⟩
  refine ⟨Complex.slitPlane_ne_zero (h u hu₀ huB huδ).1,
    Complex.slitPlane_ne_zero (h v hv₀ hvB hvδ).1,?_⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun w hw ↦ (hA w hw).1.differentiableAt)
    (fun w hw ↦ by rw [← norm_deriv_eq_norm_fderiv]; exact (hA w hw).2) hS huS hvS

private theorem binaryLocalKernel_transport {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {u v : ℂ} (hu : normalizedSinh u ≠ 0) (hv : normalizedSinh v ≠ 0) :
    binaryLocalKernel y v = binaryLocalKernel x u *
      ((↑((x/y)^2) : ℂ)*Complex.exp (-2*(logNormalizedSinh v-logNormalizedSinh u))) := by
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have he :
      Complex.exp (-2*(logNormalizedSinh v-logNormalizedSinh u)) =
        normalizedSinh u^2/normalizedSinh v^2 := by
    rw [show -2*(logNormalizedSinh v-logNormalizedSinh u) =
        (2 : ℕ)*(logNormalizedSinh u-logNormalizedSinh v) by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_sub, div_pow]
    unfold logNormalizedSinh
    rw [Complex.exp_log hu, Complex.exp_log hv]
  rw [he,binaryLocalKernel,binaryLocalKernel]
  push_cast
  field_simp

theorem binaryLocalKernel_relative_of_log_bound {C x y : ℝ} {u v : ℂ}
    (_hC : 0 ≤ C) (hx : 0 < x) (hxy : x/2 ≤ y)
    (hu : normalizedSinh u ≠ 0) (hv : normalizedSinh v ≠ 0)
    (hlog : ‖logNormalizedSinh v-logNormalizedSinh u‖ ≤ C*‖v-u‖)
    (hsmall : 2*C*‖v-u‖ ≤ 1) :
    ‖binaryLocalKernel y v-binaryLocalKernel x u‖ ≤
      ‖binaryLocalKernel x u‖ * (6*(|y-x|/x)+16*C*‖v-u‖) := by
  have hy : 0 < y := (by positivity : 0 < x/2).trans_le hxy
  let E := -2*(logNormalizedSinh v-logNormalizedSinh u)
  have hE : ‖E‖ ≤ 2*C*‖v-u‖ := by
    dsimp [E]
    rw [norm_mul, norm_neg, Complex.norm_two]
    linarith only [hlog]
  have hExp : ‖Complex.exp E-1‖ ≤ 4*C*‖v-u‖ := by
    have hh := Complex.norm_exp_sub_one_le (hE.trans hsmall)
    linarith only [hh,hE]
  let r := x/y
  have hr₀ : 0 ≤ r := div_nonneg hx.le hy.le
  have hr₂ : r ≤ 2 := by
    dsimp [r]
    rw [div_le_iff₀ hy]
    linarith only [hxy]
  have hrerr : |r-1| ≤ 2*(|y-x|/x) := by
    have he : r-1 = (x-y)/y := by dsimp [r]; field_simp
    rw [he,abs_div,abs_of_pos hy,abs_sub_comm,← mul_div_assoc]
    apply (div_le_div_iff₀ hy hx).2
    nlinarith only [mul_le_mul_of_nonneg_right hxy (abs_nonneg (y-x))]
  have hrSq : r^2 ≤ 4 := by
    exact (pow_le_pow_left₀ hr₀ hr₂ 2).trans_eq (by norm_num)
  have hqerr : ‖((r^2 : ℝ) : ℂ)-1‖ ≤ 6*(|y-x|/x) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [show r^2-1=(r-1)*(r+1) by ring,abs_mul,abs_of_nonneg (by positivity : 0 ≤ r+1)]
    have hs := mul_le_mul hrerr (show r+1 ≤ 3 by linarith) (by positivity : 0 ≤ r+1)
      (by positivity : 0 ≤ 2*(|y-x|/x))
    linarith only [hs]
  rw [binaryLocalKernel_transport hx hy hu hv]
  change ‖binaryLocalKernel x u*(((r^2 : ℝ) : ℂ)*Complex.exp E)-binaryLocalKernel x u‖ ≤ _
  rw [← mul_sub_one, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have he : ((r^2 : ℝ) : ℂ)*Complex.exp E-1 =
      ((r^2 : ℝ) : ℂ)*(Complex.exp E-1)+(((r^2 : ℝ) : ℂ)-1) := by ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_of_nonneg (sq_nonneg r)]
  have hprod := mul_le_mul hrSq hExp (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
  linarith only [hprod,hqerr]

/-- Compact-arc relative control on the normalized log-ratio kernel.
The estimate retains the full size of the real reference kernel. -/
theorem binaryLocalKernel_relative_bounded (B : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {x y : ℝ} {u v : ℂ}, 0 < x → x/2 ≤ y →
        0 ≤ u.re → u.re ≤ B → |u.im| ≤ δ →
        0 ≤ v.re → v.re ≤ B → |v.im| ≤ δ →
        2*C*‖v-u‖ ≤ 1 →
        ‖binaryLocalKernel y v-binaryLocalKernel x u‖ ≤
          ‖binaryLocalKernel x u‖ * (6*(|y-x|/x)+16*C*‖v-u‖) := by
  obtain ⟨δ,C,hδ,hC,h⟩ := logNormalizedSinh_lipschitz_region B
  refine ⟨δ,C,hδ,hC,?_⟩
  intro x y u v hx hxy hure huB huδ hvre hvB hvδ hsmall
  obtain ⟨hu,hv,hlog⟩ := h u v hure huB huδ hvre hvB hvδ
  exact binaryLocalKernel_relative_of_log_bound hC.le hx hxy hu hv hlog hsmall

noncomputable def binaryLocalQuantumLog (z x : ℂ) : ℂ :=
  Complex.log x + logNormalizedSinh (x*z/2)

theorem exp_binaryLocalQuantumLog {z x : ℂ} (hx : x ≠ 0)
    (hw : normalizedSinh (x*z/2) ≠ 0) :
    Complex.exp (binaryLocalQuantumLog z x) = x*normalizedSinh (x*z/2) := by
  unfold binaryLocalQuantumLog logNormalizedSinh
  rw [Complex.exp_add, Complex.exp_log hx, Complex.exp_log hw]

theorem exp_binaryLocalQuantumLog_eq_sinh {z x : ℂ} (hz : z ≠ 0) (hx : x ≠ 0)
    (hw : normalizedSinh (x*z/2) ≠ 0) :
    Complex.exp (binaryLocalQuantumLog z x) = 2*Complex.sinh (x*z/2)/z := by
  rw [exp_binaryLocalQuantumLog hx hw,normalizedSinh,
    ite_eq_right (div_ne_zero (mul_ne_zero hx hz) (by norm_num))]
  field_simp

noncomputable def binaryLocalQuantumLogDeriv (z x : ℂ) : ℂ :=
  if z = 0 then x⁻¹ else (z/2)*Complex.cosh (x*z/2)/Complex.sinh (x*z/2)

theorem hasDerivAt_binaryLocalQuantumLog {z x : ℂ} (hx : x ∈ Complex.slitPlane)
    (hw : normalizedSinh (x*z/2) ∈ Complex.slitPlane) :
    HasDerivAt (binaryLocalQuantumLog z) (binaryLocalQuantumLogDeriv z x) x := by
  by_cases hz : z = 0
  · subst z
    have hfun : binaryLocalQuantumLog 0 = Complex.log := by
      funext t
      simp [binaryLocalQuantumLog,logNormalizedSinh]
    rw [hfun,binaryLocalQuantumLogDeriv,ite_eq_left rfl]
    exact Complex.hasDerivAt_log hx
  have hLinear : HasDerivAt (fun t : ℂ ↦ t*z/2) (z/2) x := by
    simpa using ((hasDerivAt_id x).mul_const z).div_const 2
  have ha : AnalyticAt ℂ (binaryLocalQuantumLog z) x := by
    unfold binaryLocalQuantumLog
    have hmul : AnalyticAt ℂ (fun t : ℂ ↦ t*z) x := analyticAt_id.mul analyticAt_const
    have hA : AnalyticAt ℂ (fun t : ℂ ↦ t*z/2) x := hmul.div_const
    exact (analyticAt_clog hx).add (((analyticAt_normalizedSinh (x*z/2)).clog hw).comp
      (f := fun t : ℂ ↦ t*z/2) (x := x) hA)
  have hExp := ha.differentiableAt.hasDerivAt.cexp
  have hE : (fun t ↦ Complex.exp (binaryLocalQuantumLog z t)) =ᶠ[𝓝 x]
      fun t ↦ 2*Complex.sinh (t*z/2)/z := by
    have hca : ContinuousAt (fun t : ℂ ↦ normalizedSinh (t*z/2)) x :=
      (analyticAt_normalizedSinh (x*z/2)).continuousAt.comp'
        (f := fun t : ℂ ↦ t*z/2) (x := x) (hLinear.continuousAt)
    filter_upwards [isOpen_ne.mem_nhds (Complex.slitPlane_ne_zero hx),
      hca.eventually_ne (Complex.slitPlane_ne_zero hw)] with t ht hnorm
    exact exp_binaryLocalQuantumLog_eq_sinh hz ht hnorm
  have hR := (((Complex.hasDerivAt_sinh (x*z/2)).comp x hLinear).const_mul 2).div_const z
  have h₀ := hExp.unique (hR.congr_of_eventuallyEq hE)
  have hon : Complex.sinh (x*z/2) ≠ 0 := by
    intro hs
    have hh := exp_binaryLocalQuantumLog_eq_sinh hz (Complex.slitPlane_ne_zero hx)
      (Complex.slitPlane_ne_zero hw)
    rw [hs,mul_zero,zero_div] at hh
    exact Complex.exp_ne_zero _ hh
  have hvalue : deriv (binaryLocalQuantumLog z) x = binaryLocalQuantumLogDeriv z x := by
    rw [binaryLocalQuantumLogDeriv,ite_eq_right hz]
    rw [exp_binaryLocalQuantumLog_eq_sinh hz (Complex.slitPlane_ne_zero hx)
      (Complex.slitPlane_ne_zero hw)] at h₀
    field_simp at h₀
    apply (eq_div_iff hon).2
    calc
      _ = (2*Complex.sinh (x*z/2)*deriv (binaryLocalQuantumLog z) x)/2 := by ring
      _ = (z*Complex.cosh (x*z/2))/2 := by rw [h₀]
      _ = _ := by ring
  exact hvalue ▸ ha.differentiableAt.hasDerivAt

theorem hasDerivAt_binaryLocalQuantumLogDeriv {z : ℂ} {x : ℝ} (hx : 0 < x)
    (hw : normalizedSinh ((x : ℂ)*z/2) ≠ 0) :
    HasDerivAt (binaryLocalQuantumLogDeriv z)
      (-(binaryLocalKernel x ((x : ℂ)*z/2))) (x : ℂ) := by
  have hx₀ : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  by_cases hz : z = 0
  · subst z
    have hfun : binaryLocalQuantumLogDeriv 0 = fun t : ℂ ↦ t⁻¹ := by
      funext t
      simp [binaryLocalQuantumLogDeriv]
    rw [hfun]
    simpa [binaryLocalKernel,one_div] using hasDerivAt_inv hx₀
  let w := (x : ℂ)*z/2
  have hw₀ : w ≠ 0 := div_ne_zero (mul_ne_zero hx₀ hz) (by norm_num)
  have hs : Complex.sinh w ≠ 0 := by
    intro he
    apply hw
    rw [normalizedSinh,ite_eq_right hw₀,he,zero_div]
  have hLinear : HasDerivAt (fun t : ℂ ↦ t*z/2) (z/2) (x : ℂ) := by
    simpa using ((hasDerivAt_id (x : ℂ)).mul_const z).div_const 2
  have hC := (Complex.hasDerivAt_cosh w).comp (x : ℂ) hLinear
  have hS := (Complex.hasDerivAt_sinh w).comp (x : ℂ) hLinear
  have h := ((hC.const_mul (z/2)).div hS hs)
  have hv : -(binaryLocalKernel x w) =
      ((z/2) * (Complex.sinh w*(z/2)) * Complex.sinh w -
        ((z/2)*Complex.cosh w)*(Complex.cosh w*(z/2)))/Complex.sinh w^2 := by
    rw [binaryLocalKernel,normalizedSinh, ite_eq_right hw₀]
    have he : (x : ℂ)^2*(Complex.sinh w/w)^2 =
        (Complex.sinh w)^2/((z/2)^2) := by
      dsimp [w]
      field_simp
    rw [he,one_div_div,← neg_div]
    congr 1
    linear_combination ((z/2)^2)*Complex.cosh_sq_sub_sinh_sq w
  have hfun : binaryLocalQuantumLogDeriv z = fun t ↦ (z/2)*Complex.cosh (t*z/2)/Complex.sinh (t*z/2) := by
    funext t
    exact ite_eq_right hz
  rw [hfun,hv]
  exact h

noncomputable def binaryLocalShiftLog (z : ℂ) (a b t : ℝ) : ℂ :=
  binaryLocalQuantumLog z ((b+t : ℝ) : ℂ)-binaryLocalQuantumLog z ((a+t : ℝ) : ℂ)

noncomputable def binaryLocalShiftLogDeriv (z : ℂ) (a b t : ℝ) : ℂ :=
  binaryLocalQuantumLogDeriv z ((b+t : ℝ) : ℂ)-binaryLocalQuantumLogDeriv z ((a+t : ℝ) : ℂ)

theorem hasDerivAt_binaryLocalShiftLog {z : ℂ} {a b t : ℝ} (ha : 0 < a+t) (hb : 0 < b+t)
    (hwₐ : normalizedSinh (((a+t : ℝ) : ℂ)*z/2) ∈ Complex.slitPlane)
    (hwᵦ : normalizedSinh (((b+t : ℝ) : ℂ)*z/2) ∈ Complex.slitPlane) :
    HasDerivAt (binaryLocalShiftLog z a b) (binaryLocalShiftLogDeriv z a b t) t := by
  exact ((hasDerivAt_binaryLocalQuantumLog (Complex.ofReal_mem_slitPlane.mpr hb) hwᵦ).comp_ofReal.comp_const_add b t).sub
    ((hasDerivAt_binaryLocalQuantumLog (Complex.ofReal_mem_slitPlane.mpr ha) hwₐ).comp_ofReal.comp_const_add a t)

/-- The slope of the continued shift log is exactly the negative
integral of its reciprocal-square kernel. -/
theorem binaryLocalShiftLogDeriv_eq_kernel_integral {z : ℂ} {a b t : ℝ} (hab : a ≤ b)
    (ha : 0 < a+t)
    (hw : ∀ x ∈ Icc a b, normalizedSinh (((x+t : ℝ) : ℂ)*z/2) ≠ 0) :
    binaryLocalShiftLogDeriv z a b t =
      -∫ x in a..b, binaryLocalKernel (x+t) (((x+t : ℝ) : ℂ)*z/2) := by
  let F (x : ℝ) := binaryLocalQuantumLogDeriv z ((x+t : ℝ) : ℂ)
  let G (x : ℝ) := -(binaryLocalKernel (x+t) (((x+t : ℝ) : ℂ)*z/2))
  have hDx (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt F (G x) x :=
    ((hasDerivAt_binaryLocalQuantumLogDeriv (by linarith only [ha,hx.1]) (hw x hx)).comp_ofReal.comp_add_const x t)
  have hC : ContinuousOn G (Icc a b) := by
    have harg : Continuous (fun x : ℝ ↦ ((x+t : ℝ) : ℂ)*z/2) := by fun_prop
    have hsinh : Continuous normalizedSinh :=
      continuous_iff_continuousAt.mpr fun x ↦ (analyticAt_normalizedSinh x).continuousAt
    unfold G binaryLocalKernel
    apply ContinuousOn.neg
    apply ContinuousOn.div continuousOn_const
    · exact (((Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).pow 2).mul
        ((hsinh.comp harg).pow 2)).continuousOn
    · intro x hx
      have h0 : 0 < x+t := by linarith only [ha,hx.1]
      exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h0.ne')) (pow_ne_zero _ (hw x hx))
  have hCu : ContinuousOn G (uIcc a b) := by
    rwa [uIcc_of_le hab]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun x hx ↦ hDx x (by simpa only [uIcc_of_le hab] using hx)) hCu.intervalIntegrable
  unfold G at h
  rw [intervalIntegral.integral_neg] at h
  exact h.symm

private theorem norm_shift_difference_relative {D D' : ℝ → ℂ} {δ ε t s : ℝ}
    (hts : t ≤ s) (hd : ∀ x ∈ Icc t s, HasDerivAt D (D' x) x)
    (hbound : ∀ x ∈ Icc t s, ‖D' x+(δ : ℂ)‖ ≤ ε*δ) :
    ‖(D t-D s)-((δ*(s-t) : ℝ) : ℂ)‖ ≤ ε*δ*(s-t) := by
  let F (x : ℝ) := D x+((δ*x : ℝ) : ℂ)
  have hder (x : ℝ) (hx : x ∈ Icc t s) :
      HasDerivAt F (D' x+(δ : ℂ)) x := by
    have hl := ((hasDerivAt_id x).const_mul δ).ofReal_comp
    change HasDerivAt (fun x : ℝ ↦ ((δ*x : ℝ) : ℂ)) ((δ*1 : ℝ) : ℂ) x at hl
    have h := (hd x hx).add hl
    change HasDerivAt F _ x at h
    simpa only [mul_one] using h
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hder x hx).hasDerivWithinAt) hbound (convex_Icc t s)
    (left_mem_Icc.mpr hts) (right_mem_Icc.mpr hts)
  dsimp [F] at h
  rw [abs_of_nonneg (sub_nonneg.mpr hts)] at h
  have he : (D t-D s)-((δ*(s-t) : ℝ) : ℂ) =
      -(D s+((δ*s : ℝ) : ℂ)-(D t+((δ*t : ℝ) : ℂ))) := by push_cast; ring
  rw [he,norm_neg]
  exact h

/-- Matching controls the complex log-ratio error relative to the
total displacement, with no loss at a vanishing displacement. -/
theorem binaryLocalMatchedLog_relative {ι : Type*} [Fintype ι]
    {D D' : ℝ → ℂ} {δ ε : ℝ} {t s : ι → ℝ}
    (hts : ∀ i, t i ≤ s i)
    (hd : ∀ i x, x ∈ Icc (t i) (s i) → HasDerivAt D (D' x) x)
    (hbound : ∀ i x, x ∈ Icc (t i) (s i) → ‖D' x+(δ : ℂ)‖ ≤ ε*δ) :
    ‖(∑ i, (D (t i)-D (s i))) - ((δ*(∑ i, (s i-t i)) : ℝ) : ℂ)‖ ≤
      ε*δ*(∑ i, (s i-t i)) := by
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa only [Complex.ofReal_mul,Complex.ofReal_sub] using
      norm_shift_difference_relative (hts i) (hd i) (hbound i)

end Foulkes.FixedScale
