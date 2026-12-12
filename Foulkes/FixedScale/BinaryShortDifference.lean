import Foulkes.FixedScale.BinaryMatchedError

namespace Foulkes.FixedScale

/-- Exponentiation turns an absolute logarithmic bound into a relative
bound on the difference, with saturation at log-ratio one. -/
theorem norm_sub_le_saturated_logRatio {P Q W : ℂ} (hPQ : P = Q*Complex.exp W) :
    ‖P-Q‖ ≤ (Real.exp 1+2)*min 1 ‖W‖*max ‖P‖ ‖Q‖ := by
  by_cases hW : ‖W‖ ≤ 1
  · have hExp : ‖Complex.exp W-1‖ ≤ ‖W‖*Real.exp ‖W‖ := by
      simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp W 1
    rw [min_eq_right hW,show P-Q=Q*(Complex.exp W-1) by rw [hPQ]; ring,norm_mul]
    calc
      _ ≤ ‖Q‖*(‖W‖*Real.exp ‖W‖) := mul_le_mul_of_nonneg_left hExp (norm_nonneg Q)
      _ ≤ ‖Q‖*(‖W‖*(Real.exp 1+2)) := by
        gcongr
        exact (Real.exp_le_exp.mpr hW).trans (by linarith)
      _ = (Real.exp 1+2)*‖W‖*‖Q‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  · rw [min_eq_left (le_of_not_ge hW),mul_one]
    have h : ‖P‖+‖Q‖ ≤ 2*max ‖P‖ ‖Q‖ := by
      linarith only [le_max_left ‖P‖ ‖Q‖,le_max_right ‖P‖ ‖Q‖]
    exact (norm_sub_le _ _).trans (h.trans (mul_le_mul_of_nonneg_right
      (by linarith only [Real.exp_pos 1]) ((norm_nonneg P).trans (le_max_left _ _))))

private theorem min_one_mul_bound {x R : ℝ} (hR : 1 ≤ R) :
    min 1 (R*x) ≤ R*min 1 x := by
  by_cases h : x ≤ 1
  · rw [min_eq_right h]
    exact min_le_right _ _
  · rw [min_eq_left (le_of_not_ge h),mul_one]
    exact (min_le_left _ _).trans hR

/-- The short-group multiplier is bounded by the capped actual
reference slope times the square of the tail size. -/
theorem binaryCommonHeadValue_short_difference :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ {K a b i j : ℕ}, 0 < K → 2*K ≤ a → a ≤ b →
      ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ {rows : BinarySmallShapes K}, rows ∈ binarySmallShapeSet m →
      ∀ {β θ : ℝ}, 0 ≤ β →
        ((b : ℝ)+K)*|θ| ≤ η → C*(β*K+((b : ℝ)+K)*|θ|) ≤ 1 →
        6*((K : ℝ)/a)+8*C*(β*K+((b : ℝ)+K)*|θ|) ≤ 1/2 →
        let Q := binaryCommonHeadValue a b m rows β θ
        let F := binaryCommonHeadValue b a m rows β θ
        ‖Q-F‖ ≤ 3*(Real.exp 1+2)*min 1 (binaryReferenceSlope β a b*(K : ℝ)^2)*max ‖Q‖ ‖F‖ := by
  obtain ⟨η₀,C,hη,hC,hW⟩ := binaryCommonLocalLogRatio_norm_le
  let η := min η₀ 1
  refine ⟨η,C,lt_min hη (by norm_num),hC,?_⟩
  intro K a b i j hK ha hab m hm rows hrows β θ hβ hθ hsmall hε Q F
  let δ := binaryReferenceSlope β a b
  let W := binaryCommonLocalLogRatio a b m rows (binaryVerticalPoint β θ)
  let ε := 6*((K : ℝ)/a)+8*C*(β*K+((b : ℝ)+K)*|θ|)
  have hE : Q = F*Complex.exp W :=
    binaryCommonHeadValue_eq_mul_exp_ratio_inner ha (by omega) hab hm hrows hβ
      ((hθ.trans (min_le_right _ _)).trans_lt (by norm_num : (1 : ℝ) < 2))
  have hδ : 0 ≤ δ := by
    unfold δ binaryReferenceSlope
    apply intervalIntegral.integral_nonneg (by exact_mod_cast hab)
    intro x hx
    exact (binaryRealKernel_pos hβ ((by exact_mod_cast (show 0 < a by omega) : (0 : ℝ) < a).trans_le hx.1)).le
  have hNK : ‖W‖ ≤ 3*(δ*(K : ℝ)^2) := by
    have hw : ‖W‖ ≤ 2*(1+ε)*δ*(K : ℝ)^2 :=
      by simpa only [W,ε,δ,add_assoc] using
        hW hK ha hab hm hrows hβ (hθ.trans (min_le_left _ _)) hsmall
    refine hw.trans ?_
    rw [mul_assoc (2*(1+ε))]
    exact mul_le_mul_of_nonneg_right (by linarith only [hε]) (by positivity)
  calc
    _ ≤ (Real.exp 1+2)*min 1 ‖W‖*max ‖Q‖ ‖F‖ := norm_sub_le_saturated_logRatio hE
    _ ≤ (Real.exp 1+2)*(3*min 1 (δ*(K : ℝ)^2))*max ‖Q‖ ‖F‖ := by
      have hh := (min_le_min_left (1 : ℝ) hNK).trans
        (min_one_mul_bound (by norm_num : (1 : ℝ) ≤ 3))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity))
        ((norm_nonneg Q).trans (le_max_left _ _))
    _ = _ := by dsimp [δ]; ring

end Foulkes.FixedScale
