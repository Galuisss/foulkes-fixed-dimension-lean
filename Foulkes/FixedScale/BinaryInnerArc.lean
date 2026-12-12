import Foulkes.FixedScale.BinaryVariance
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.MetricSpace.Thickening

open Filter Topology Set Foulkes.Finite

namespace Foulkes.FixedScale

noncomputable def normalizedSinh (z : ℂ) : ℂ :=
  if z = 0 then 1 else Complex.sinh z / z

@[simp]
theorem normalizedSinh_zero : normalizedSinh 0 = 1 := by simp [normalizedSinh]

/-- The quotient sinh(z)/z with its removable singularity filled in is
analytic at the origin as well as at every other point. -/
theorem analyticAt_normalizedSinh (z : ℂ) : AnalyticAt ℂ normalizedSinh z := by
  by_cases hz : z = 0
  · subst z
    have hs : AnalyticAt ℂ Complex.sinh (0 : ℂ) := Complex.analyticAt_sinh
    have ho := hs.analyticOrderAt_eq_one_of_zero_deriv_ne_zero Complex.sinh_zero
      (by rw [(Complex.hasDerivAt_sinh 0).deriv, Complex.cosh_zero]; exact one_ne_zero)
    obtain ⟨g,hg,_hgn,he⟩ := hs.analyticOrderAt_eq_natCast.mp ho
    have he' : Complex.sinh =ᶠ[𝓝 0] fun z ↦ z*g z := by
      change ∀ᶠ z : ℂ in 𝓝 0, Complex.sinh z = z*g z
      simpa only [sub_zero, pow_one, smul_eq_mul] using he
    have h0 : g 0 = 1 := by
      have hd := he'.deriv_eq
      have hprod := ((hasDerivAt_id (0 : ℂ)).mul hg.differentiableAt.hasDerivAt).deriv
      change deriv (fun z : ℂ ↦ z*g z) 0 = _ at hprod
      rw [(Complex.hasDerivAt_sinh 0).deriv, Complex.cosh_zero, hprod] at hd
      simpa only [one_mul, id_eq, zero_mul, add_zero] using hd.symm
    refine hg.congr ?_
    filter_upwards [he'] with w hw
    by_cases hw₀ : w = 0
    · simp [hw₀,h0]
    · rw [normalizedSinh, ite_eq_right hw₀, hw, mul_comm, mul_div_cancel_right₀ _ hw₀]
  · refine (Complex.analyticAt_sinh.div analyticAt_id hz).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    simp [normalizedSinh, hw]

theorem normalizedSinh_mem_slitPlane_ofReal (x : ℝ) (hx : 0 ≤ x) :
    normalizedSinh (x : ℂ) ∈ Complex.slitPlane := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hxpos := lt_of_le_of_ne hx (Ne.symm hx0)
  have he : normalizedSinh (x : ℂ) = (↑(Real.sinh x / x) : ℂ) := by
    rw [normalizedSinh, ite_eq_right (by exact_mod_cast hx0), Complex.ofReal_div, Complex.ofReal_sinh]
  rw [he]
  exact Complex.ofReal_mem_slitPlane.mpr (div_pos (Real.sinh_pos_iff.mpr hxpos) hxpos)

noncomputable def logNormalizedSinh (z : ℂ) : ℂ := Complex.log (normalizedSinh z)

/-- All three derivatives of the regularized log kernel are uniformly
bounded in a complex neighborhood of any bounded nonnegative real interval. -/
theorem logNormalizedSinh_derivatives_bounded (B : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ z : ℂ, 0 ≤ z.re → z.re ≤ B → |z.im| ≤ δ →
        normalizedSinh z ∈ Complex.slitPlane ∧ AnalyticAt ℂ logNormalizedSinh z ∧
        ‖deriv logNormalizedSinh z‖ ≤ C ∧
        ‖deriv (deriv logNormalizedSinh) z‖ ≤ C ∧
        ‖deriv (deriv (deriv logNormalizedSinh)) z‖ ≤ C := by
  let K := Complex.ofReal '' Icc (0 : ℝ) B
  let U := normalizedSinh ⁻¹' Complex.slitPlane
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hU : IsOpen U := Complex.isOpen_slitPlane.preimage
    (continuous_iff_continuousAt.mpr fun z ↦ (analyticAt_normalizedSinh z).continuousAt)
  have hKU : K ⊆ U := by
    rintro z ⟨x,hx,rfl⟩
    exact normalizedSinh_mem_slitPlane_ofReal x hx.1
  obtain ⟨δ,hδ,hthick⟩ := hK.exists_cthickening_subset_open hU hKU
  let T := Metric.cthickening δ K
  have hT : IsCompact T := hK.cthickening
  have ha (z : ℂ) (hz : z ∈ T) : AnalyticAt ℂ logNormalizedSinh z :=
    (analyticAt_normalizedSinh z).clog (hthick hz)
  let D (z : ℂ) := ‖deriv logNormalizedSinh z‖ +
    ‖deriv (deriv logNormalizedSinh) z‖ + ‖deriv (deriv (deriv logNormalizedSinh)) z‖
  have hD : ContinuousOn D T := continuousOn_of_forall_continuousAt fun z hz ↦
    (((ha z hz).deriv.continuousAt.norm).add ((ha z hz).deriv.deriv.continuousAt.norm)).add
      ((ha z hz).deriv.deriv.deriv.continuousAt.norm)
  obtain ⟨C,hC⟩ := (hT.image_of_continuousOn hD).bddAbove
  refine ⟨δ,max C 1,hδ,(by norm_num : (0 : ℝ) < 1).trans_le (le_max_right _ _),?_⟩
  intro z hz₀ hzB hzδ
  have hzK : (z.re : ℂ) ∈ K := ⟨z.re,⟨hz₀,hzB⟩,rfl⟩
  have hdist : dist z (z.re : ℂ) ≤ δ := by
    have he : z-(z.re : ℂ) = (z.im : ℂ)*Complex.I := by
      apply Complex.ext <;> simp
    rw [dist_eq_norm, he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hzδ
  have hzT : z ∈ T := Metric.cthickening_subset_of_subset δ (singleton_subset_iff.mpr hzK)
    (by simpa only [Metric.cthickening_singleton, hδ.le, Metric.mem_closedBall] using hdist)
  have hzC : D z ≤ max C 1 := (hC (show D z ∈ D '' T from ⟨z,hzT,rfl⟩)).trans (le_max_left _ _)
  refine ⟨hthick hzT,ha z hzT,?_,?_,?_⟩ <;>
    dsimp [D] at hzC <;> linarith only [hzC, norm_nonneg (deriv logNormalizedSinh z),
      norm_nonneg (deriv (deriv logNormalizedSinh) z), norm_nonneg (deriv (deriv (deriv logNormalizedSinh)) z)]

noncomputable def binaryComplexGaussianFactor (d n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (z/2)^(d*n) * geometricComplete (Complex.exp (-z)) d n

theorem binaryComplexGaussianFactor_eq_contour (d n : ℕ) (β θ : ℝ) :
    binaryComplexGaussianFactor d n ((β : ℂ)+(θ : ℂ)*Complex.I) =
      completeWeight (complexInnerWeight (d := d) (binaryHeadOnContour β θ)) n := by
  rw [binaryHeadOnContour_eq_exp, binary_completeWeight_eq_geometricComplete (Complex.exp_ne_zero _)]
  unfold binaryComplexGaussianFactor
  rw [← Complex.exp_sub]
  have h (z : ℂ) : -z/2-z/2=-z := by ring
  rw [h]

private theorem mul_normalizedSinh_eq_exp {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ≠ 0) :
    (t : ℂ)*normalizedSinh ((t : ℂ)*z/2) =
      Complex.exp ((t : ℂ)*z/2)*(1-Complex.exp (-(t : ℂ)*z))/z := by
  have ht₀ : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hz₀ : (t : ℂ)*z/2 ≠ 0 := div_ne_zero (mul_ne_zero ht₀ hz) (by norm_num)
  rw [normalizedSinh, ite_eq_right hz₀, Complex.sinh, mul_sub, mul_one, ← Complex.exp_add]
  have h : (t : ℂ)*z/2 + -(t : ℂ)*z = -((t : ℂ)*z/2) := by ring
  rw [h]
  field_simp

noncomputable def binaryNormalizedSinhProduct (d n : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.range n,
    (((d : ℝ)+j+1 : ℝ) : ℂ)*normalizedSinh ((((d : ℝ)+j+1 : ℝ) : ℂ)*z/2) /
    ((((j : ℝ)+1 : ℝ) : ℂ)*normalizedSinh ((((j : ℝ)+1 : ℝ) : ℂ)*z/2))

/-- The continued hyperbolic-sine product is the genuine binary
character on the positive real half-plane. -/
theorem binaryComplexGaussianFactor_eq_normalizedSinhProduct {z : ℂ} (hz : 0 < z.re)
    (d n : ℕ) : binaryComplexGaussianFactor d n z = binaryNormalizedSinhProduct d n z := by
  let q := Complex.exp (-z)
  have hq₁ : ‖q‖ < 1 := by
    dsimp [q]
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz)
  have hq (j : ℕ) : q^(j+1) ≠ 1 := by
    intro h
    have hh := norm_nonneg q
    have hlt : ‖q‖^(j+1) < (1 : ℝ) := pow_lt_one₀ hh hq₁ (by omega)
    rw [← norm_pow, h, norm_one] at hlt
    exact (lt_irrefl 1 hlt)
  have hz₀ : z ≠ 0 := fun h ↦ by simp [h] at hz
  let x := Complex.exp (z/2)
  unfold binaryComplexGaussianFactor binaryNormalizedSinhProduct
  change x^(d*n)*geometricComplete q d n = _
  have hxpow : (x^d)^n = ∏ _ ∈ Finset.range n, x^d := by rw [Finset.prod_const, Finset.card_range]
  rw [geometricComplete_eq_qBinomial hq, qBinomial_eq_prod hq, pow_mul, hxpow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hcast (k : ℕ) : q^k = Complex.exp (-(k : ℂ)*z) := by
    dsimp [q]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [mul_normalizedSinh_eq_exp (show 0 < (d : ℝ)+j+1 by positivity) hz₀,
    mul_normalizedSinh_eq_exp (show 0 < (j : ℝ)+1 by positivity) hz₀, hcast, hcast]
  push_cast
  have e₀ : Complex.exp (((d : ℂ)+j+1)*z/2) =
      x^d*Complex.exp (((j : ℂ)+1)*z/2) := by
    dsimp [x]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    ring
  rw [e₀]
  have hd : 1-Complex.exp (-((j : ℂ)+1)*z) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact (by simpa only [Nat.cast_succ, hcast] using hq j :
      Complex.exp (-((j : ℂ)+1)*z) ≠ 1).symm
  field_simp [Complex.exp_ne_zero, hz₀, hd]

private theorem continuous_binaryComplexGaussianFactor (d n : ℕ) :
    Continuous (binaryComplexGaussianFactor d n) := by
  unfold binaryComplexGaussianFactor geometricComplete
  simp_rw [completeWeight_eq_sum_piAntidiag]
  fun_prop

private theorem continuousAt_binaryNormalizedSinhProduct (d n : ℕ) {z : ℂ}
    (hz : ∀ j ∈ Finset.range n, normalizedSinh ((((j : ℝ)+1 : ℝ) : ℂ)*z/2) ≠ 0) :
    ContinuousAt (binaryNormalizedSinhProduct d n) z := by
  unfold binaryNormalizedSinhProduct
  apply tendsto_finsetProd
  intro j hj
  have ht : (↑((j : ℝ)+1) : ℂ) ≠ 0 := by exact_mod_cast (show (j : ℝ)+1 ≠ 0 by positivity)
  have hl (t : ℝ) : ContinuousAt (fun w : ℂ ↦ (t : ℂ)*normalizedSinh ((t : ℂ)*w/2)) z := by
    have ha := (analyticAt_normalizedSinh ((t : ℂ)*z/2)).continuousAt
    have hc : ContinuousAt (fun w : ℂ ↦ (t : ℂ)*w/2) z := by
      exact (continuousAt_const.mul continuousAt_id).div_const _
    exact (ha.comp' (f := fun w : ℂ ↦ (t : ℂ)*w/2) (x := z) hc).const_mul _
  exact (hl _).div (hl _) (mul_ne_zero ht (hz j hj))

theorem binaryComplexGaussianFactor_eq_normalizedSinhProduct_closed {z : ℂ} (hz : 0 ≤ z.re)
    (d n : ℕ) (hden : ∀ j ∈ Finset.range n, normalizedSinh ((((j : ℝ)+1 : ℝ) : ℂ)*z/2) ≠ 0) :
    binaryComplexGaussianFactor d n z = binaryNormalizedSinhProduct d n z := by
  let f (t : ℝ) := z+(t : ℂ)
  have hf₀ : Tendsto f (𝓝 (0 : ℝ)) (𝓝 z) := by
    have hc : Continuous f := by dsimp [f]; fun_prop
    simpa only [f, Complex.ofReal_zero, add_zero] using (hc.continuousAt (x := 0)).tendsto
  have hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 z) := hf₀.mono_left nhdsWithin_le_nhds
  have hG := (continuous_binaryComplexGaussianFactor d n).continuousAt.tendsto.comp hf
  have hP := (continuousAt_binaryNormalizedSinhProduct d n hden).tendsto.comp hf
  have he : (binaryComplexGaussianFactor d n ∘ f) =ᶠ[𝓝[>] (0 : ℝ)]
      (binaryNormalizedSinhProduct d n ∘ f) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : 0 < t := ht
    exact binaryComplexGaussianFactor_eq_normalizedSinhProduct
      (show 0 < (f t).re by simp only [f, Complex.add_re, Complex.ofReal_re]; linarith) d n
  exact tendsto_nhds_unique hG (hP.congr' he.symm)

noncomputable def binaryGaussianLog (d n : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, (logNormalizedSinh ((((d : ℝ)+j+1 : ℝ) : ℂ)*z/2) -
    logNormalizedSinh ((((j : ℝ)+1 : ℝ) : ℂ)*z/2))

noncomputable def binaryGaussianLogConstant (d n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (((d : ℝ)+j+1 : ℝ) : ℂ) / (((j : ℝ)+1 : ℝ) : ℂ)

/-- Exponentiating the regularized Gaussian logarithm recovers the
actual character, including the zero-tilt segment of the local arc. -/
theorem binaryComplexGaussianFactor_eq_exp_log {z : ℂ} (hz : 0 ≤ z.re) (d n : ℕ)
    (hnum : ∀ j ∈ Finset.range n, normalizedSinh ((((d : ℝ)+j+1 : ℝ) : ℂ)*z/2) ≠ 0)
    (hden : ∀ j ∈ Finset.range n, normalizedSinh ((((j : ℝ)+1 : ℝ) : ℂ)*z/2) ≠ 0) :
    binaryComplexGaussianFactor d n z = binaryGaussianLogConstant d n * Complex.exp (binaryGaussianLog d n z) := by
  rw [binaryComplexGaussianFactor_eq_normalizedSinhProduct_closed hz d n hden]
  unfold binaryGaussianLogConstant binaryGaussianLog binaryNormalizedSinhProduct logNormalizedSinh
  rw [Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Complex.exp_sub, Complex.exp_log (hnum j hj), Complex.exp_log (hden j hj), mul_div_mul_comm]

theorem iteratedDeriv_mul_left (m : ℕ) (f : ℂ → ℂ) (a : ℂ) :
    iteratedDeriv m (fun z ↦ f (a*z)) = fun z ↦ a^m*iteratedDeriv m f (a*z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [iteratedDeriv_succ, ih, deriv_const_mul_field']
    funext z
    rw [deriv_comp_mul_left a (iteratedDeriv m f), smul_eq_mul, pow_succ]
    ring

/-- On an inner arc with bounded scaled size, the genuine Gaussian
character has a regular logarithm, with the expected third-derivative bound. -/
theorem binaryGaussianLog_bounded_third (B : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (z : ℂ) (d n : ℕ), 0 ≤ z.re → ((d+n : ℕ) : ℝ)*z.re ≤ 2*B →
        ((d+n : ℕ) : ℝ)*|z.im| ≤ 2*δ →
        binaryComplexGaussianFactor d n z =
          binaryGaussianLogConstant d n * Complex.exp (binaryGaussianLog d n z) ∧
        AnalyticAt ℂ (binaryGaussianLog d n) z ∧
        ‖iteratedDeriv 3 (binaryGaussianLog d n) z‖ ≤ C*n*((d+n : ℕ) : ℝ)^3 := by
  obtain ⟨δ,C,hδ,hC,h⟩ := logNormalizedSinh_derivatives_bounded B
  refine ⟨δ,C,hδ,hC,?_⟩
  intro z d n hz hB hθ
  let f (t : ℝ) (w : ℂ) := logNormalizedSinh ((t : ℂ)*w/2)
  let a (t : ℝ) : ℂ := ((t/2 : ℝ) : ℂ)
  have he (t : ℝ) (w : ℂ) : (t : ℂ)*w/2 = a t*w := by dsimp [a]; push_cast; ring
  have hf (t : ℝ) : f t = fun w ↦ logNormalizedSinh (a t*w) := by
    funext w
    change logNormalizedSinh ((t : ℂ)*w/2) = _
    rw [he]
  have hscaled {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ ((d+n : ℕ) : ℝ)) :
      normalizedSinh ((t : ℂ)*z/2) ∈ Complex.slitPlane ∧
      AnalyticAt ℂ (f t) z ∧ ‖iteratedDeriv 3 (f t) z‖ ≤ C*(t/2)^3 := by
    have hre : (a t*z).re = (t/2)*z.re := by simp [a, Complex.mul_re]
    have him : (a t*z).im = (t/2)*z.im := by simp [a, Complex.mul_im]
    have hrel := mul_le_mul_of_nonneg_right htN hz
    have himl := mul_le_mul_of_nonneg_right htN (abs_nonneg z.im)
    have him' : |(a t*z).im| ≤ δ := by
      rw [him, abs_mul, abs_of_nonneg (by positivity : 0 ≤ t/2)]
      linarith only [hθ, himl]
    obtain ⟨hsl,hA,_,_,hthird⟩ := h _ (by rw [hre]; positivity)
      (by rw [hre]; linarith only [hB,hrel]) him'
    rw [he, hf]
    refine ⟨hsl,hA.comp (by fun_prop),?_⟩
    rw [iteratedDeriv_mul_left, norm_mul, norm_pow, show ‖a t‖ = t/2 by
      exact Complex.norm_of_nonneg (by positivity)]
    have hh : ‖iteratedDeriv 3 logNormalizedSinh (a t*z)‖ ≤ C := by
      simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hthird
    exact ((mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (t/2)^3))).trans_eq (mul_comm _ _)
  have ht (j : ℕ) (hj : j ∈ Finset.range n) :
      (j : ℝ)+1 ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj)
  have hnum (j : ℕ) (hj : j ∈ Finset.range n) :
      normalizedSinh ((((d : ℝ)+j+1 : ℝ) : ℂ)*z/2) ∈ Complex.slitPlane ∧
      AnalyticAt ℂ (f ((d : ℝ)+j+1)) z ∧
      ‖iteratedDeriv 3 (f ((d : ℝ)+j+1)) z‖ ≤ C*(((d : ℝ)+j+1)/2)^3 :=
    hscaled (by positivity) (by push_cast; linarith only [ht j hj])
  have hden (j : ℕ) (hj : j ∈ Finset.range n) :
      normalizedSinh ((((j : ℝ)+1 : ℝ) : ℂ)*z/2) ∈ Complex.slitPlane ∧
      AnalyticAt ℂ (f ((j : ℝ)+1)) z ∧
      ‖iteratedDeriv 3 (f ((j : ℝ)+1)) z‖ ≤ C*(((j : ℝ)+1)/2)^3 :=
    hscaled (by positivity) (by push_cast; linarith only [ht j hj, show (d : ℝ) ≥ 0 by positivity])
  have han (j : ℕ) (hj : j ∈ Finset.range n) :
      AnalyticAt ℂ (fun z ↦ f ((d : ℝ)+j+1) z-f ((j : ℝ)+1) z) z :=
    (hnum j hj).2.1.sub (hden j hj).2.1
  refine ⟨binaryComplexGaussianFactor_eq_exp_log hz d n
    (fun j hj ↦ Complex.slitPlane_ne_zero (hnum j hj).1)
    (fun j hj ↦ Complex.slitPlane_ne_zero (hden j hj).1),?_,?_⟩
  · unfold binaryGaussianLog
    exact Finset.analyticAt_fun_sum _ (fun j hj ↦ han j hj)
  · change ‖iteratedDeriv 3 (fun z ↦ ∑ j ∈ Finset.range n,
      (f ((d : ℝ)+j+1) z-f ((j : ℝ)+1) z)) z‖ ≤ _
    rw [iteratedDeriv_fun_sum (fun j hj ↦ (han j hj).contDiffAt)]
    refine (norm_sum_le _ _).trans ?_
    have hcell (j : ℕ) (hj : j ∈ Finset.range n) :
        ‖iteratedDeriv 3 (fun z ↦ f ((d : ℝ)+j+1) z-f ((j : ℝ)+1) z) z‖ ≤
          C*((d+n : ℕ) : ℝ)^3 := by
      rw [iteratedDeriv_fun_sub (hnum j hj).2.1.contDiffAt (hden j hj).2.1.contDiffAt]
      refine (norm_sub_le _ _).trans ((add_le_add (hnum j hj).2.2 (hden j hj).2.2).trans ?_)
      have hN : 0 ≤ ((d+n : ℕ) : ℝ) := by positivity
      have h1 : ((d : ℝ)+j+1)/2 ≤ ((d+n : ℕ) : ℝ)/2 := by push_cast; linarith only [ht j hj]
      have h2 : ((j : ℝ)+1)/2 ≤ ((d+n : ℕ) : ℝ)/2 := by
        push_cast
        linarith only [ht j hj, show (d : ℝ) ≥ 0 by positivity]
      have ha : C*(((d : ℝ)+j+1)/2)^3 ≤ C*(((d+n : ℕ) : ℝ)/2)^3 := by gcongr
      have hb : C*(((j : ℝ)+1)/2)^3 ≤ C*(((d+n : ℕ) : ℝ)/2)^3 := by gcongr
      nlinarith only [ha,hb,show 0 ≤ C*((d+n : ℕ) : ℝ)^3 by positivity]
    calc
      _ ≤ ∑ _ ∈ Finset.range n, C*((d+n : ℕ) : ℝ)^3 := Finset.sum_le_sum hcell
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end Foulkes.FixedScale
