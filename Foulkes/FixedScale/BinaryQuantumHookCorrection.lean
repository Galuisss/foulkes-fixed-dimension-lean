import Foulkes.FixedScale.BinaryComplexStrip
import Foulkes.FixedScale.BinaryZeroVariance

open Set

namespace Foulkes.FixedScale

noncomputable def binaryQuantumHookCorrection (β t : ℝ) : ℝ :=
  (logNormalizedSinh ((t*β/2 : ℝ) : ℂ)).re

@[simp] theorem binaryQuantumHookCorrection_zero_arg (β : ℝ) : binaryQuantumHookCorrection β 0 = 0 := by
  simp [binaryQuantumHookCorrection,logNormalizedSinh]

@[simp] theorem binaryQuantumHookCorrection_zero_tilt (t : ℝ) : binaryQuantumHookCorrection 0 t = 0 := by
  simp [binaryQuantumHookCorrection,logNormalizedSinh]

theorem binaryQuantum_eq_mul_exp_hookCorrection {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 < t) :
    binaryQuantum β t = t*Real.exp (binaryQuantumHookCorrection β t) := by
  by_cases hβ₀ : β = 0
  · simp [hβ₀]
  have hpos : 0 < t*β/2 := div_pos (mul_pos ht (lt_of_le_of_ne hβ (Ne.symm hβ₀))) (by norm_num)
  rw [binaryQuantumHookCorrection,logNormalizedSinh,normalizedSinh_ofReal,Complex.log_ofReal_re,
    Real.exp_log (realNormalizedSinh_pos hpos.le),realNormalizedSinh,ite_eq_right hpos.ne',
    binaryQuantum_eq_sinh hβ₀,mul_comm β t]
  field_simp

/-- The per-hook logarithmic correction changes at rate O(β²H),
uniformly up to the largest hook H with βH bounded. -/
theorem binaryQuantumHookCorrection_sub_le :
    ∃ A : ℝ, 0 < A ∧ ∀ {β u v H : ℝ}, 0 ≤ β → 0 ≤ u → u ≤ v → v ≤ H → β*H ≤ 2 →
      |binaryQuantumHookCorrection β v-binaryQuantumHookCorrection β u| ≤ A*H*β^2*(v-u) := by
  obtain ⟨δ,A,hδ,hA,h⟩ := logNormalizedSinh_derivatives_bounded 1
  refine ⟨A,hA,?_⟩
  intro β u v H hβ hu huv hvH hβH
  have han (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) := h (x : ℂ)
    (by simpa only [Complex.ofReal_re] using hx.1)
    (by simpa only [Complex.ofReal_re] using hx.2)
    (by simpa only [Complex.ofReal_im,abs_zero] using hδ.le)
  have hFirst (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      ‖deriv logNormalizedSinh (x : ℂ)‖ ≤ A*x := by
    have hD (y : ℝ) (hy : y ∈ Icc (0 : ℝ) x) : HasDerivAt
        (fun s : ℝ ↦ deriv logNormalizedSinh (s : ℂ)) (deriv (deriv logNormalizedSinh) (y : ℂ)) y :=
      (han y ⟨hy.1,hy.2.trans hx.2⟩).2.1.deriv.differentiableAt.hasDerivAt.comp_ofReal
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy ↦ (hD y hy).hasDerivWithinAt)
      (fun y hy ↦ (han y ⟨hy.1,hy.2.trans hx.2⟩).2.2.2.1)
      (convex_Icc (0 : ℝ) x) (left_mem_Icc.mpr hx.1) (right_mem_Icc.mpr hx.1)
    simpa only [Complex.ofReal_zero,logNormalizedSinh_first_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hx.1] using hm
  let x := u*β/2
  let y := v*β/2
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxy : x ≤ y := by dsimp [x,y]; gcongr
  have hy : y ≤ 1 := by
    dsimp [y]
    nlinarith only [mul_le_mul_of_nonneg_right hvH hβ,hβH]
  have hD (s : ℝ) (hs : s ∈ Icc x y) : HasDerivAt
      (fun q : ℝ ↦ logNormalizedSinh (q : ℂ)) (deriv logNormalizedSinh (s : ℂ)) s :=
    (han s ⟨hx.trans hs.1,hs.2.trans hy⟩).2.1.differentiableAt.hasDerivAt.comp_ofReal
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hD s hs).hasDerivWithinAt)
    (fun s hs ↦ (hFirst s ⟨hx.trans hs.1,hs.2.trans hy⟩).trans
      (mul_le_mul_of_nonneg_left hs.2 hA.le))
    (convex_Icc x y) (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy)
  have hL : |(logNormalizedSinh (y : ℂ)-logNormalizedSinh (x : ℂ)).re| ≤ A*y*(y-x) :=
    (Complex.abs_re_le_norm _).trans (by simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hxy)] using hm)
  unfold binaryQuantumHookCorrection
  rw [← Complex.sub_re]
  refine hL.trans ?_
  have he : A*y*(y-x) = (A*v*β^2*(v-u))/4 := by dsimp [x,y]; ring
  rw [he]
  have hnon : 0 ≤ A*v*β^2*(v-u) :=
    mul_nonneg (mul_nonneg (mul_nonneg hA.le (hu.trans huv)) (sq_nonneg _)) (sub_nonneg.mpr huv)
  refine (show A*v*β^2*(v-u)/4 ≤ A*v*β^2*(v-u) by linarith only [hnon]).trans ?_
  gcongr

theorem binaryQuantumHookCorrection_nonneg {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 ≤ t) :
    0 ≤ binaryQuantumHookCorrection β t := by
  let x := t*β/2
  have hx : 0 ≤ x := by unfold x; positivity
  have hx₁ : 1 ≤ realNormalizedSinh x := by
    by_cases h₀ : x = 0
    · simp [h₀,realNormalizedSinh]
    · have hX := lt_of_le_of_ne hx (Ne.symm h₀)
      rw [realNormalizedSinh,ite_eq_right h₀,le_div_iff₀ hX,one_mul]
      have h := Real.sinh_sub_id_strictMono.monotone hx
      simpa only [Real.sinh_zero,sub_self,sub_nonneg] using h
  unfold binaryQuantumHookCorrection logNormalizedSinh
  rw [normalizedSinh_ofReal,Complex.log_ofReal_re]
  exact Real.log_nonneg hx₁

end Foulkes.FixedScale
