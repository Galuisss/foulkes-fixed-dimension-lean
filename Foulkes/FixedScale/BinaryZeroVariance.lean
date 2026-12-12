import Foulkes.FixedScale.BinaryLocalKernel

open Filter Topology Set
open scoped BigOperators

namespace Foulkes.FixedScale

private theorem sinh_eq_mul_normalizedSinh (z : ℂ) :
    Complex.sinh z = z*normalizedSinh z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [normalizedSinh,ite_eq_right hz]
    field_simp

private theorem cosh_eq_normalizedSinh_first :
    Complex.cosh = fun z ↦ normalizedSinh z+z*deriv normalizedSinh z := by
  funext z
  have h := (hasDerivAt_id z).mul (analyticAt_normalizedSinh z).differentiableAt.hasDerivAt
  have he : (fun z ↦ z*normalizedSinh z) = Complex.sinh := funext (fun z ↦ (sinh_eq_mul_normalizedSinh z).symm)
  change HasDerivAt (fun z ↦ z*normalizedSinh z) _ z at h
  rw [he] at h
  simpa only [id_eq,one_mul] using (Complex.hasDerivAt_sinh z).unique h

private theorem sinh_eq_normalizedSinh_second :
    Complex.sinh = fun z ↦ 2*deriv normalizedSinh z+z*deriv (deriv normalizedSinh) z := by
  funext z
  have h := ((analyticAt_normalizedSinh z).differentiableAt.hasDerivAt).add
    ((hasDerivAt_id z).mul (analyticAt_normalizedSinh z).deriv.differentiableAt.hasDerivAt)
  change HasDerivAt (fun z ↦ normalizedSinh z+z*deriv normalizedSinh z) _ z at h
  rw [← cosh_eq_normalizedSinh_first] at h
  have hu := (Complex.hasDerivAt_cosh z).unique h
  simpa only [id_eq,one_mul,← two_mul,add_assoc,← add_assoc] using hu

private theorem normalizedSinh_first_zero : deriv normalizedSinh 0 = 0 := by
  have h := congrFun sinh_eq_normalizedSinh_second 0
  simp only [Complex.sinh_zero,zero_mul,add_zero] at h
  linear_combination -h/2

private theorem normalizedSinh_second_zero : deriv (deriv normalizedSinh) 0 = (1 : ℂ)/3 := by
  have h := (((analyticAt_normalizedSinh (0 : ℂ)).deriv.differentiableAt.hasDerivAt).const_mul 2).add
    ((hasDerivAt_id (0 : ℂ)).mul (analyticAt_normalizedSinh (0 : ℂ)).deriv.deriv.differentiableAt.hasDerivAt)
  change HasDerivAt (fun z ↦ 2*deriv normalizedSinh z+z*deriv (deriv normalizedSinh) z) _ 0 at h
  rw [← sinh_eq_normalizedSinh_second] at h
  have he := (Complex.hasDerivAt_sinh 0).unique h
  simp only [Complex.cosh_zero,id_eq,one_mul,zero_mul,add_zero] at he
  linear_combination -he/3

theorem logNormalizedSinh_first_zero : deriv logNormalizedSinh 0 = 0 := by
  have h := ((Complex.hasDerivAt_log
    (show normalizedSinh 0 ∈ Complex.slitPlane by simp)).comp 0
      (analyticAt_normalizedSinh 0).differentiableAt.hasDerivAt).deriv
  change deriv logNormalizedSinh 0 = _ at h
  rw [h,normalizedSinh_first_zero,mul_zero]

theorem logNormalizedSinh_second_zero :
    deriv (deriv logNormalizedSinh) 0 = (1 : ℂ)/3 := by
  have hC : Continuous normalizedSinh :=
    continuous_iff_continuousAt.mpr fun z ↦ (analyticAt_normalizedSinh z).continuousAt
  have hsl : normalizedSinh 0 ∈ Complex.slitPlane := by simp
  have hE : deriv logNormalizedSinh =ᶠ[𝓝 0] fun z ↦ deriv normalizedSinh z/normalizedSinh z := by
    filter_upwards [(Complex.isOpen_slitPlane.preimage hC).mem_nhds hsl] with z hz
    have h := ((Complex.hasDerivAt_log hz).comp z
      (analyticAt_normalizedSinh z).differentiableAt.hasDerivAt).deriv
    change deriv logNormalizedSinh z = _ at h
    rw [h,div_eq_mul_inv,mul_comm]
  rw [hE.deriv_eq]
  have hD := ((analyticAt_normalizedSinh (0 : ℂ)).deriv.differentiableAt.hasDerivAt.div
    (analyticAt_normalizedSinh (0 : ℂ)).differentiableAt.hasDerivAt
    (by simp : normalizedSinh 0 ≠ 0))
  change HasDerivAt (fun z ↦ deriv normalizedSinh z/normalizedSinh z) _ (0 : ℂ) at hD
  rw [hD.deriv]
  simp [normalizedSinh_second_zero,normalizedSinh_first_zero]

theorem iteratedDeriv_binary_log_kernel_at_zero (t : ℝ) :
    iteratedDeriv 2 (fun z : ℂ ↦ logNormalizedSinh ((t : ℂ)*z/2)) 0 =
      (t : ℂ)^2/12 := by
  let c : ℂ := ((t/2 : ℝ) : ℂ)
  have he : (fun z : ℂ ↦ logNormalizedSinh ((t : ℂ)*z/2)) = fun z ↦ logNormalizedSinh (c*z) := by
    funext z
    congr 1
    dsimp [c]
    push_cast
    ring
  rw [he,iteratedDeriv_mul_left]
  simp only [mul_zero]
  have hd : iteratedDeriv 2 logNormalizedSinh 0 = (1 : ℂ)/3 := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using logNormalizedSinh_second_zero
  rw [hd]
  dsimp [c]
  push_cast
  ring

private theorem analyticAt_binary_log_kernel_zero (t : ℝ) :
    AnalyticAt ℂ (fun z : ℂ ↦ logNormalizedSinh ((t : ℂ)*z/2)) 0 := by
  have h₂ : (2 : ℂ) ≠ 0 := by norm_num
  have h₁ : AnalyticAt ℂ (fun z : ℂ ↦ (t : ℂ)*z/2) 0 := by fun_prop
  have hg : AnalyticAt ℂ logNormalizedSinh 0 := by
    change AnalyticAt ℂ (fun z ↦ Complex.log (normalizedSinh z)) 0
    exact (analyticAt_normalizedSinh 0).clog (by simp)
  exact hg.comp_of_eq h₁ (by simp)

private theorem sum_range_succ_complex (n : ℕ) :
    (∑ j ∈ Finset.range n, ((j : ℂ)+1)) = (n : ℂ)*(n+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring

/-- The centered Gaussian subset product has variance
\(dn(d+n+1)/12\) at zero tilt. -/
theorem binaryGaussianLog_second_at_zero (d n : ℕ) :
    iteratedDeriv 2 (binaryGaussianLog d n) 0 = (d : ℂ)*n*(d+n+1)/12 := by
  have hA (j : ℕ) : AnalyticAt ℂ (fun z : ℂ ↦
      logNormalizedSinh ((((d : ℝ)+j+1 : ℝ) : ℂ)*z/2) -
        logNormalizedSinh ((((j : ℝ)+1 : ℝ) : ℂ)*z/2)) 0 :=
    (analyticAt_binary_log_kernel_zero _).sub (analyticAt_binary_log_kernel_zero _)
  unfold binaryGaussianLog
  rw [iteratedDeriv_fun_sum (fun j _ ↦ (hA j).contDiffAt)]
  have he (j : ℕ) : iteratedDeriv 2 (fun z : ℂ ↦
      logNormalizedSinh ((((d : ℝ)+j+1 : ℝ) : ℂ)*z/2) -
        logNormalizedSinh ((((j : ℝ)+1 : ℝ) : ℂ)*z/2)) 0 =
      ((d : ℂ)^2)/12 + ((d : ℂ)/6)*((j : ℂ)+1) := by
    rw [iteratedDeriv_fun_sub (analyticAt_binary_log_kernel_zero _).contDiffAt
      (analyticAt_binary_log_kernel_zero _).contDiffAt,
      iteratedDeriv_binary_log_kernel_at_zero,iteratedDeriv_binary_log_kernel_at_zero]
    push_cast
    ring
  simp_rw [he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    ← Finset.mul_sum,sum_range_succ_complex]
  ring

end Foulkes.FixedScale
