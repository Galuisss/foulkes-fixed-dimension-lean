import Foulkes.FixedScale.BinarySaddleCalibration

open scoped BigOperators

namespace Foulkes.FixedScale

/-- Every genuine head has variance of the same saddle order, for
both zero tilt and the positive admissible tilt. -/
theorem binaryActual_saddle_variance :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {K d n i j : ℕ}, 3*K ≤ d → K ≤ n →
      ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ {rows : BinarySmallShapes K}, rows ∈ binarySmallShapeSet m →
      ∀ {β M : ℝ}, 4 ≤ M → (K : ℝ) ≤ M/2 → M ≤ d → M ≤ (n-∑ v, m v : ℕ)*2 →
      0 ≤ β → β*M ≤ 4 → (((d+n : ℕ) : ℝ) ≤ binaryCompactDiameter*M ∨ binaryWideTilt ≤ β*M) →
      let V := (iteratedDeriv 2 (binaryCommonHeadLog d n m rows) (β : ℂ)).re
      c*M^3 ≤ V ∧ V ≤ C*M^3 := by
  obtain ⟨C₀,hC₀,hCompact⟩ := binaryCommonHeadLog_variance_upper_compact
  let A := binaryCompactDiameter
  let b := binaryWideTilt
  have hA : 0 < A := by unfold A; linarith only [binaryCompactDiameter_lower]
  have hb : 0 < b := binaryWideTilt_pos
  let c := min (1/24 : ℝ) (1/(384*Real.cosh 2^3))
  let C := max (C₀*A*(A+1)^2) (8/b^3+4/b^2)
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hC : 0 < C := (show 0 < C₀*A*(A+1)^2 by positivity).trans_le (le_max_left _ _)
  refine ⟨c,C,hc,hC,?_⟩
  intro K d n i j hd hn m hm rows hrows β M hM hKM hMd hMq hβ hβM hreg V
  have hMp : 0 < M := by linarith only [hM]
  have hMcube : 0 < M^3 := pow_pos hMp _
  have hMq' : M/2 ≤ (n-∑ v, m v : ℕ) := by
    linarith only [hMq]
  constructor
  · rcases hβ.eq_or_lt with hβ₀ | hβ₀
    · subst β
      have h := binaryCommonHeadLog_variance_lower_zero (n := n) hd hm hrows
      let q := n-∑ v, m v
      have hq : M/2 ≤ (q : ℝ) := hMq'
      have hD : M ≤ (d : ℝ)+q+1 := by linarith only [hMd,hq,hM]
      calc
        _ ≤ (1/24 : ℝ)*M^3 := mul_le_mul_of_nonneg_right (min_le_left _ _) hMcube.le
        _ = M*(M/2)*M/12 := by ring
        _ ≤ (d : ℝ)*q*(d+q+1)/12 := by gcongr
        _ ≤ _ := by simpa only [V,Complex.ofReal_zero] using h
    · have hβM' : β*(M/2) ≤ 2 := by nlinarith only [hβM]
      have hG := binaryGaussianVariance_lower_scale hβ₀ (show 2 ≤ M/2 by linarith only [hM])
        (show M/2 ≤ (d : ℝ) by linarith only [hMd,hM]) hMq' hβM'
      have hV := binaryCommonHeadLog_variance_lower_positive (n := n) hd hm hrows hβ₀
      calc
        _ ≤ (1/(384*Real.cosh 2^3))*M^3 := mul_le_mul_of_nonneg_right (min_le_right _ _) hMcube.le
        _ = (M/2)^3/(48*Real.cosh 2^3) := by ring
        _ ≤ _ := hG.trans hV
  · rcases hreg with hcompact | hwide
    · have hR : 0 < (A+1)*M := by positivity
      have hsize : ((d+n+K : ℕ) : ℝ) ≤ (A+1)*M := by
        rw [Nat.cast_add]
        nlinarith only [hcompact,hKM,hM]
      have hnM : (n : ℝ) ≤ A*M := by
        rw [Nat.cast_add] at hcompact
        linarith only [hcompact,Nat.cast_nonneg d (α := ℝ)]
      calc
        _ ≤ C₀*n*((A+1)*M)^2 := hCompact (by omega) hn hm hrows hβ hR hsize
        _ ≤ C₀*(A*M)*((A+1)*M)^2 := by gcongr
        _ = (C₀*A*(A+1)^2)*M^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hMcube.le
    · have hbβ : b/M ≤ β := (div_le_iff₀ hMp).2 hwide
      have hβp := (div_pos hb hMp).trans_le hbβ
      have hh := binaryCommonHeadLog_variance_upper_positive (n := n) hd hm hrows hβp
      have hK' : (K : ℝ) ≤ M := by linarith only [hKM,hM]
      calc
        _ ≤ 8/β^3+4*(K : ℝ)/β^2 := hh
        _ ≤ 8/(b/M)^3+4*M/(b/M)^2 := by gcongr
        _ = (8/b^3+4/b^2)*M^3 := by
          field_simp [hb.ne',hMp.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hMcube.le

theorem binary_sqrt_variance_bounds {M V c C : ℝ} (hM : 0 ≤ M) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hlo : c*M^3 ≤ V) (hhi : V ≤ C*M^3) :
    Real.sqrt c*(M*Real.sqrt M) ≤ Real.sqrt V ∧ Real.sqrt V ≤ Real.sqrt C*(M*Real.sqrt M) := by
  have hV : 0 ≤ V := (by positivity : 0 ≤ c*M^3).trans hlo
  have hs (a : ℝ) (ha : 0 ≤ a) : (Real.sqrt a*(M*Real.sqrt M))^2 = a*M^3 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hM]
    ring
  constructor
  · apply (Real.le_sqrt (by positivity) hV).2
    simpa only [hs c hc] using hlo
  · apply (Real.sqrt_le_left (by positivity)).2
    simpa only [hs C hC] using hhi

end Foulkes.FixedScale
