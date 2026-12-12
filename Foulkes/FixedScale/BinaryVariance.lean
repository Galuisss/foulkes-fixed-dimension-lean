import Foulkes.FixedScale.BinaryOuterArc

open Filter Topology Set

namespace Foulkes.FixedScale

noncomputable def binaryBose (β t : ℝ) : ℝ := t/(Real.exp (β*t)-1)

noncomputable def binaryJ (β t : ℝ) : ℝ :=
  t^2*Real.exp (β*t)/(Real.exp (β*t)-1)^2

private theorem binary_exp_pos_sub_one {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    0 < Real.exp (β*t)-1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβ ht))

theorem hasDerivAt_binaryLogFactor {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    HasDerivAt (fun b ↦ Real.log (1-Real.exp (-b*t))) (binaryBose β t) β := by
  have he := ((hasDerivAt_id β).neg.mul_const t).exp
  have hn : 0 < 1-Real.exp (-β*t) := sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) ht))
  have hl := ((hasDerivAt_const β (1 : ℝ)).sub he).log hn.ne'
  have hE : Real.exp (-(β*t)) * (Real.exp (β*t)-1) = 1-Real.exp (-(β*t)) := by
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hc : binaryBose β t = Real.exp (-β*t)*t/(1-Real.exp (-β*t)) := by
    unfold binaryBose
    rw [div_eq_div_iff (binary_exp_pos_sub_one hβ ht).ne' hn.ne']
    rw [mul_right_comm _ t _, neg_mul, hE, mul_comm]
  rw [hc]
  simpa only [Pi.sub_apply, Pi.neg_apply, id_eq, neg_one_mul, zero_sub,
    mul_neg, neg_neg] using hl

theorem hasDerivAt_binaryBose {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    HasDerivAt (fun b ↦ binaryBose b t) (-binaryJ β t) β := by
  have he := (((hasDerivAt_id β).mul_const t).exp.sub_const 1)
  have h := (hasDerivAt_const β t).div he (binary_exp_pos_sub_one hβ ht).ne'
  have hc : -binaryJ β t = (0*(Real.exp (β*t)-1)-t*(Real.exp (β*t)*t)) /
      (Real.exp (β*t)-1)^2 := by unfold binaryJ; ring
  rw [hc]
  change HasDerivAt (fun b ↦ t/(Real.exp (b*t)-1)) _ β at h
  simpa only [binaryBose, id_eq, one_mul] using h

private theorem log_gaussianFactor_eq_sum {β : ℝ} (hβ : 0 < β) (d n : ℕ) :
    Real.log (gaussianFactor β d n) =
      β*((d : ℝ)*n)/2 +
        ∑ j ∈ Finset.range n, (Real.log (1-Real.exp (-β*((d : ℝ)+j+1))) -
          Real.log (1-Real.exp (-β*((j : ℝ)+1)))) := by
  unfold gaussianFactor
  rw [Real.log_prod fun j _ ↦ (div_pos (binaryQuantum_pos (by positivity))
    (binaryQuantum_pos (by positivity))).ne']
  have he (x : ℝ) (hx : 0 < x) : Real.log (binaryQuantum β x) =
      β*x/2 + (Real.log (1-Real.exp (-β*x))-Real.log β) := by
    have hx' : 0 < 1-Real.exp (-β*x) := sub_pos.mpr
      (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) hx))
    rw [log_binaryQuantum hx, thetaLog, thetaShape, ite_eq_right hβ.ne',
      Real.log_div hx'.ne' hβ.ne']
  have hterm (j : ℕ) :
      Real.log (binaryQuantum β ((d : ℝ)+j+1) / binaryQuantum β ((j : ℝ)+1)) =
        β*d/2 + (Real.log (1-Real.exp (-β*((d : ℝ)+j+1))) -
          Real.log (1-Real.exp (-β*((j : ℝ)+1)))) := by
    rw [Real.log_div (binaryQuantum_pos (by positivity)).ne' (binaryQuantum_pos (by positivity)).ne',
      he _ (by positivity), he _ (by positivity)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

noncomputable def binaryGaussianSlope (β : ℝ) (d n : ℕ) : ℝ :=
  (d : ℝ)*n/2 - ∑ j ∈ Finset.range n,
    (binaryBose β ((j : ℝ)+1)-binaryBose β ((d : ℝ)+j+1))

noncomputable def binaryGaussianVariance (β : ℝ) (d n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (binaryJ β ((j : ℝ)+1)-binaryJ β ((d : ℝ)+j+1))

/-- The exact positive-tilt derivative of the Gaussian product. -/
theorem hasDerivAt_log_gaussianFactor {β : ℝ} (hβ : 0 < β) (d n : ℕ) :
    HasDerivAt (fun b ↦ Real.log (gaussianFactor b d n)) (binaryGaussianSlope β d n) β := by
  have he : (fun b ↦ Real.log (gaussianFactor b d n)) =ᶠ[𝓝 β]
      fun b ↦ b*((d : ℝ)*n)/2 +
        ∑ j ∈ Finset.range n, (Real.log (1-Real.exp (-b*((d : ℝ)+j+1))) -
          Real.log (1-Real.exp (-b*((j : ℝ)+1)))) :=
    (eventually_gt_nhds hβ).mono fun _ hb ↦ log_gaussianFactor_eq_sum hb d n
  have hsum := HasDerivAt.fun_sum (u := Finset.range n) fun j _ ↦
    (hasDerivAt_binaryLogFactor hβ (show 0 < (d : ℝ)+j+1 by positivity)).sub
      (hasDerivAt_binaryLogFactor hβ (show 0 < (j : ℝ)+1 by positivity))
  have hlin := ((hasDerivAt_id β).mul_const ((d : ℝ)*n)).div_const 2
  have h := (hlin.add hsum).congr_of_eventuallyEq he
  convert h using 1
  simp only [binaryGaussianSlope, one_mul, Finset.sum_sub_distrib]
  ring

/-- The exact Hessian of the positive-tilt Gaussian product. -/
theorem hasDerivAt_binaryGaussianSlope {β : ℝ} (hβ : 0 < β) (d n : ℕ) :
    HasDerivAt (fun b ↦ binaryGaussianSlope b d n) (binaryGaussianVariance β d n) β := by
  have hsum := HasDerivAt.fun_sum (u := Finset.range n) fun j _ ↦
    (hasDerivAt_binaryBose hβ (show 0 < (j : ℝ)+1 by positivity)).sub
      (hasDerivAt_binaryBose hβ (show 0 < (d : ℝ)+j+1 by positivity))
  have h := (hasDerivAt_const β ((d : ℝ)*n/2)).sub hsum
  have he : binaryGaussianVariance β d n =
      0 - ∑ j ∈ Finset.range n, (-binaryJ β ((j : ℝ)+1) - -binaryJ β ((d : ℝ)+j+1)) := by
    simp only [zero_sub, ← Finset.sum_neg_distrib, binaryGaussianVariance]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [he]
  exact h

private theorem sinh_ge_self {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have h := Real.sinh_sub_id_strictMono.monotone hu
  simp only [Real.sinh_zero, sub_self, sub_nonneg] at h
  exact h

private theorem sinh_le_mul_cosh {u B : ℝ} (hu : 0 < u) (huB : u ≤ B) :
    Real.sinh u ≤ u*Real.cosh B := by
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hu
    Real.continuous_sinh.continuousOn (fun v _ ↦ Real.hasDerivAt_sinh v)
  rw [Real.sinh_zero, sub_zero, sub_zero] at he
  have h := Real.cosh_strictMonoOn.monotoneOn hv.1.le (hv.1.le.trans (hv.2.le.trans huB))
    (hv.2.le.trans huB)
  rw [he, div_le_iff₀ hu] at h
  linarith only [h]

private theorem sinh_deficit_lower {u : ℝ} (hu : 0 ≤ u) :
    u^3/3 ≤ u*Real.cosh u-Real.sinh u := by
  let f (x : ℝ) := x*Real.cosh x-Real.sinh x-x^3/3
  have hf (x : ℝ) : HasDerivAt f (x*(Real.sinh x-x)) x := by
    have h := (((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub
      (Real.hasDerivAt_sinh x)).sub (((hasDerivAt_id x).pow 3).div_const 3)
    change HasDerivAt f _ x at h
    convert h using 2
    simp
    ring
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (continuousOn_of_forall_continuousAt fun x _ ↦ (hf x).continuousAt)
      (fun x _ ↦ (hf x).hasDerivWithinAt) (fun x hx ↦ by
        rw [interior_Ici] at hx
        exact mul_nonneg hx.le (sub_nonneg.mpr (sinh_ge_self hx.le)))
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) (show u ∈ Ici 0 from hu) hu
  simpa only [f, Real.sinh_zero, zero_mul, sub_self, zero_pow (by norm_num : (3 : ℕ) ≠ 0),
    zero_div, sub_nonneg] using h

noncomputable def sinhRatioSq (u : ℝ) : ℝ := (u/Real.sinh u)^2

theorem hasDerivAt_sinhRatioSq {u : ℝ} (hu : 0 < u) :
    HasDerivAt sinhRatioSq (-(2*u*(u*Real.cosh u-Real.sinh u)/Real.sinh u^3)) u := by
  have hden : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
  have h := ((hasDerivAt_id u).div (Real.hasDerivAt_sinh u) hden.ne').pow 2
  change HasDerivAt sinhRatioSq _ u at h
  convert h using 2
  simp
  field_simp
  ring

theorem sinhRatioSq_difference_lower {u v B : ℝ} (hu : 0 < u) (huv : u ≤ v) (hvB : v ≤ B) :
    2*u*(v-u)/(3*Real.cosh B^3) ≤ sinhRatioSq u-sinhRatioSq v := by
  rcases huv.eq_or_lt with rfl | huv
  · simp
  have hcont : ContinuousOn sinhRatioSq (Icc u v) :=
    continuousOn_of_forall_continuousAt fun w hw ↦ (hasDerivAt_sinhRatioSq (hu.trans_le hw.1)).continuousAt
  obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope sinhRatioSq
    (fun w ↦ -(2*w*(w*Real.cosh w-Real.sinh w)/Real.sinh w^3)) huv hcont
    (fun w hw ↦ hasDerivAt_sinhRatioSq (hu.trans hw.1))
  have hw₀ := hu.trans hw.1
  have hwB := hw.2.le.trans hvB
  have hsinh := sinh_le_mul_cosh hw₀ hwB
  have hsinh₀ := Real.sinh_pos_iff.mpr hw₀
  have hden : Real.sinh w^3 ≤ w^3*Real.cosh B^3 := by
    rw [← mul_pow]
    gcongr
  have hbound : 2*u/(3*Real.cosh B^3) ≤ 2*w*(w*Real.cosh w-Real.sinh w)/Real.sinh w^3 := by
    calc
      _ ≤ 2*w/(3*Real.cosh B^3) := div_le_div_of_nonneg_right (by linarith only [hw.1]) (by positivity)
      _ = (2*w*(w^3/3))/(w^3*Real.cosh B^3) := by field_simp
      _ ≤ (2*w*(w^3/3))/Real.sinh w^3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sinh_deficit_lower hw₀.le) (by positivity)) (by positivity)
  rw [eq_div_iff (sub_ne_zero.mpr huv.ne')] at he
  have hm := mul_le_mul_of_nonneg_right hbound (sub_nonneg.mpr huv.le)
  rw [div_mul_eq_mul_div] at hm
  linarith only [he,hm]

private theorem binaryJ_eq_sinhRatioSq {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    binaryJ β t = sinhRatioSq (β*t/2)/β^2 := by
  have hu : 0 < β*t/2 := by positivity
  have hs : 0 < Real.sinh (β*t/2) := Real.sinh_pos_iff.mpr hu
  have he : Real.exp (β*t) = Real.exp (β*t/2)^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hden : Real.exp (β*t/2)^2-1 ≠ 0 := he ▸ (binary_exp_pos_sub_one hβ ht).ne'
  rw [binaryJ, sinhRatioSq, he, Real.sinh_eq, Real.exp_neg]
  field_simp [hβ.ne', Real.exp_ne_zero, hden]

/-- The real Hessian kernel has a uniform drop on compact scaled
intervals. The bound remains finite as the positive tilt tends to zero. -/
theorem binaryJ_diff_lower {β t s B : ℝ} (hβ : 0 < β) (ht : 0 < t) (hts : t ≤ s)
    (hB : β*s/2 ≤ B) :
    t*(s-t)/(6*Real.cosh B^3) ≤ binaryJ β t-binaryJ β s := by
  rw [binaryJ_eq_sinhRatioSq hβ ht, binaryJ_eq_sinhRatioSq hβ (ht.trans_le hts), ← sub_div]
  have h := sinhRatioSq_difference_lower (show 0 < β*t/2 by positivity)
    (show β*t/2 ≤ β*s/2 by gcongr) hB
  apply (le_div_iff₀ (by positivity : 0 < β^2)).2
  have he : t*(s-t)/(6*Real.cosh B^3)*β^2 = 2*(β*t/2)*(β*s/2-β*t/2)/(3*Real.cosh B^3) := by ring
  rwa [he]

theorem binaryJ_strictAntiOn {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (binaryJ β) (Ioi 0) := by
  intro t ht s hs hts
  exact sub_pos.mp ((div_pos (mul_pos ht (sub_pos.mpr hts))
    (by positivity : 0 < 6*Real.cosh (β*s/2)^3)).trans_le (binaryJ_diff_lower hβ ht hts.le le_rfl))

theorem binaryGaussianVariance_lower_cutoff {β D B : ℝ} (hβ : 0 < β) (hD : 0 ≤ D)
    {d n L : ℕ} (hDd : D ≤ d) (hLn : L ≤ n) (hB : β*(D+(L : ℝ))/2 ≤ B) :
    D*(L : ℝ)^2/(12*Real.cosh B^3) ≤ binaryGaussianVariance β d n := by
  let F (j : ℕ) := binaryJ β ((j : ℝ)+1)-binaryJ β ((d : ℝ)+j+1)
  have hterm (j : ℕ) : 0 ≤ F j := by
    apply sub_nonneg.mpr
    exact (binaryJ_strictAntiOn hβ).antitoneOn (show (j : ℝ)+1 ∈ Ioi 0 by simp; positivity)
      (show (d : ℝ)+j+1 ∈ Ioi 0 by simp; positivity)
      (by linarith only [show (0 : ℝ) ≤ d by positivity])
  have hlower (j : ℕ) (hj : j ∈ Finset.range L) :
      D*((j : ℝ)+1)/(6*Real.cosh B^3) ≤ F j := by
    have hj' : (j : ℝ)+1 ≤ L := by exact_mod_cast (Finset.mem_range.mp hj)
    have hcap : β*(((j : ℝ)+1)+D)/2 ≤ B := by
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (show (j : ℝ)+1+D ≤ D+L by linarith only [hj']) hβ.le) (by norm_num)).trans hB
    have hsteep := binaryJ_diff_lower hβ (t := (j : ℝ)+1) (s := (j : ℝ)+1+D)
      (by positivity) (by linarith only [hD]) hcap
    rw [show (j : ℝ)+1+D-((j : ℝ)+1)=D by ring, mul_comm ((j : ℝ)+1) D] at hsteep
    exact hsteep.trans (sub_le_sub_left
      ((binaryJ_strictAntiOn hβ).antitoneOn (show (j : ℝ)+1+D ∈ Ioi 0 by simp; positivity)
        (show (d : ℝ)+j+1 ∈ Ioi 0 by simp; positivity) (by linarith only [hDd])) _)
  have hsum : ∀ m : ℕ, (∑ j ∈ Finset.range m, ((j : ℝ)+1)) = (m : ℝ)*(m+1)/2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hsum' (j : ℕ) : D*((j : ℝ)+1)/(6*Real.cosh B^3) =
      (D/(6*Real.cosh B^3))*((j : ℝ)+1) := by ring
  calc
    _ ≤ D/(6*Real.cosh B^3)*((L : ℝ)*(L+1)/2) := by
      have ht : (L : ℝ)^2 ≤ (L : ℝ)*(L+1) := by nlinarith only [show (0 : ℝ) ≤ L by positivity]
      have h := mul_le_mul_of_nonneg_left ht (show 0 ≤ D/(12*Real.cosh B^3) by positivity)
      have hc : Real.cosh B ≠ 0 := (Real.cosh_pos B).ne'
      convert h using 1; field_simp; ring
    _ = ∑ j ∈ Finset.range L, D*((j : ℝ)+1)/(6*Real.cosh B^3) := by
      simp_rw [hsum', ← Finset.mul_sum, hsum]
    _ ≤ ∑ j ∈ Finset.range L, F j := Finset.sum_le_sum hlower
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hLn) (fun j _ _ ↦ hterm j)

/-- The actual zero-color logarithmic variance has the (M^3) lower
bound throughout the positive-tilt portion of the inner arc. -/
theorem binaryGaussianVariance_lower_scale {β M B : ℝ} (hβ : 0 < β) (hM : 2 ≤ M)
    {d n : ℕ} (hMd : M ≤ d) (hMn : M ≤ n) (hB : β*M ≤ B) :
    M^3/(48*Real.cosh B^3) ≤ binaryGaussianVariance β d n := by
  let L := ⌊M⌋₊
  have hM₀ : 0 ≤ M := by linarith
  have hL : (L : ℝ) ≤ M := Nat.floor_le hM₀
  have hL' : M/2 ≤ (L : ℝ) := by have := Nat.lt_floor_add_one M; linarith
  have hLn : L ≤ n := by exact_mod_cast hL.trans hMn
  have hcap : β*(M+(L : ℝ))/2 ≤ B := by
    have h := mul_le_mul_of_nonneg_left hL hβ.le
    linarith only [h,hB]
  have hs := (sq_le_sq₀ (by positivity : 0 ≤ M/2) (by positivity : 0 ≤ (L : ℝ))).2 hL'
  have he : M^3/(48*Real.cosh B^3) = M*(M/2)^2/(12*Real.cosh B^3) := by ring
  rw [he]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs hM₀) (by positivity)).trans
    (binaryGaussianVariance_lower_cutoff hβ hM₀ hMd hLn hcap)

end Foulkes.FixedScale
