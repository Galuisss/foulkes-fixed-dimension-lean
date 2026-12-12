import Foulkes.FixedScale.BinaryComplexCurvature

namespace Foulkes.FixedScale

noncomputable def binaryScaledLogKernel (t : ℝ) (z : ℂ) : ℂ :=
  logNormalizedSinh ((t : ℂ)*z/2)

theorem binaryScaledLogKernel_comp (t : ℝ) :
    binaryScaledLogKernel t = fun z ↦ logNormalizedSinh ((((t/2 : ℝ) : ℂ))*z) := by
  funext z
  unfold binaryScaledLogKernel
  congr 1
  push_cast
  ring

/-- Second and third derivatives of a scaled regularized logarithm are
bounded by the corresponding powers of the scale. The scale can bound
its hook parameter or the reciprocal of the real tilt. -/
theorem binaryScaledLogKernel_derivatives_bounded :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {t R : ℝ} {z : ℂ},
      0 ≤ t → 0 < R → 0 ≤ z.re → t*|z.im| ≤ η →
      (t ≤ R ∨ 1 ≤ R*z.re) →
      AnalyticAt ℂ (binaryScaledLogKernel t) z ∧
      ‖iteratedDeriv 2 (binaryScaledLogKernel t) z‖ ≤ C*R^2 ∧
      ‖iteratedDeriv 3 (binaryScaledLogKernel t) z‖ ≤ C*R^3 := by
  obtain ⟨δ,D,hδ,hD,hK⟩ := logNormalizedSinh_derivatives_bounded 1
  let η := min δ 1
  let C := max D 74
  refine ⟨η,C,lt_min hδ (by norm_num),lt_max_of_lt_right (by norm_num),?_⟩
  intro t R z ht hR hz hi hor
  let c : ℂ := ((t/2 : ℝ) : ℂ)
  let w := c*z
  have hre : w.re = (t/2)*z.re := by simp [w,c,Complex.mul_re]
  have him : w.im = (t/2)*z.im := by simp [w,c,Complex.mul_im]
  have hwre : 0 ≤ w.re := by rw [hre]; positivity
  have hwim : |w.im| ≤ η := by
    rw [him,abs_mul,abs_of_nonneg (by positivity : 0 ≤ t/2)]
    have hη : 0 ≤ η := (lt_min hδ (by norm_num)).le
    linarith only [hi,hη]
  have hwim' : |w.im| < 1 := by
    rw [him,abs_mul,abs_of_nonneg (by positivity : 0 ≤ t/2)]
    linarith only [hi,min_le_right δ (1 : ℝ)]
  have hC : 0 ≤ C := (le_max_left D 74).trans_lt' hD |>.le
  have hA : AnalyticAt ℂ logNormalizedSinh w :=
    (analyticAt_normalizedSinh w).clog (normalizedSinh_mem_slitPlane_half_strip hwre hwim')
  have hbound (k : ℕ) (hk : k = 2 ∨ k = 3) :
      (t/2)^k*‖iteratedDeriv k logNormalizedSinh w‖ ≤ C*R^k := by
    by_cases hwr : w.re ≤ 1
    · have htR : t/2 ≤ R := by
        rcases hor with htR | hRz
        · linarith only [ht,htR]
        · have hz₀ : 0 < z.re := by
            by_contra! hzz
            have hprod := mul_nonpos_of_nonneg_of_nonpos hR.le hzz
            linarith only [hprod,hRz]
          apply le_of_mul_le_mul_right _ hz₀
          rw [← hre]
          exact hwr.trans hRz
      have hlog := hK w hwre hwr (hwim.trans (min_le_left _ _))
      have hder : ‖iteratedDeriv k logNormalizedSinh w‖ ≤ D := by
        rcases hk with hk | hk
        · simpa only [hk,iteratedDeriv_succ,iteratedDeriv_zero] using hlog.2.2.2.1
        · simpa only [hk,iteratedDeriv_succ,iteratedDeriv_zero] using hlog.2.2.2.2
      calc
        _ ≤ R^k*C := mul_le_mul (pow_le_pow_left₀ (by positivity) htR k)
          (hder.trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
        _ = _ := mul_comm _ _
    · have hw₀ : 0 < w.re := by linarith only [not_le.mp hwr]
      have ht₂ : t/2 ≤ R*w.re := by
        rcases hor with htR | hRz
        · exact (show t/2 ≤ R by linarith only [ht,htR]).trans
            (le_mul_of_one_le_right hR.le (not_le.mp hwr).le)
        · rw [hre,← mul_assoc,mul_comm R (t/2),mul_assoc]
          exact le_mul_of_one_le_right (by positivity) hRz
      have htR : t/2/w.re ≤ R := (div_le_iff₀ hw₀).2 ht₂
      have hder : ‖iteratedDeriv k logNormalizedSinh w‖ ≤ C/w.re^k := by
        rcases hk with hk | hk
        · subst k
          simp only [iteratedDeriv_succ,iteratedDeriv_zero]
          exact (logNormalizedSinh_second_norm_le (not_le.mp hwr).le hwim').trans
            (div_le_div_of_nonneg_right ((by norm_num : (9 : ℝ) ≤ 74).trans (le_max_right _ _)) (by positivity))
        · subst k
          simp only [iteratedDeriv_succ,iteratedDeriv_zero]
          exact (logNormalizedSinh_third_norm_le (not_le.mp hwr).le hwim').trans
            (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
      calc
        _ ≤ (t/2)^k*(C/w.re^k) := mul_le_mul_of_nonneg_left hder (by positivity)
        _ = C*(t/2/w.re)^k := by rw [div_pow (t/2) w.re]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htR k) hC
  rw [binaryScaledLogKernel_comp]
  have hlin : AnalyticAt ℂ (fun v : ℂ ↦ c*v) z := by fun_prop
  refine ⟨AnalyticAt.fun_comp (f := fun v : ℂ ↦ c*v) (g := logNormalizedSinh) (x := z) hA hlin,?_,?_⟩
  all_goals rw [iteratedDeriv_mul_left,norm_mul,norm_pow,
    show ‖c‖ = t/2 from Complex.norm_of_nonneg (by positivity)]
  · exact hbound 2 (Or.inl rfl)
  · exact hbound 3 (Or.inr rfl)

end Foulkes.FixedScale
