import Foulkes.Transition.EmptyReferenceSample

namespace Foulkes.FixedScale.Transition

open Real Filter Topology Spatial
noncomputable section

/-- The actual mixed count is uniformly at least a fixed multiple of
the reference scale throughout the real empty-count chart. -/
theorem eventually_emptyCount_ge_scale {r : ℕ} (q : CaseSequence r) (ref : ℕ → Sample r)
    (hr : Assembly.RangeData q) (href : ∀ᶠ n in atTop, EmptyReferenceSample (q n) (ref n))
    (w : ℕ → ℝ → Fin (r+2) → ℝ) (s ξ : ℕ → ℝ → ℝ)
    (hreal : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1,
      (∀ i, w n t i < 0) ∧ (∀ i, |w n t i-(ref n).z.v i| * width (ref n).z.v i ≤ 1/2) ∧
      ξ n t ∈ Set.Icc (-1:ℝ) 0 ∧
      s n t = interpolatedCountMean (q n).a (q n).b (fun k => exp (w n t k)) t (ξ n t)) :
    ∃ c > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1, c*(q n).scale ≤ s n t := by
  obtain ⟨K,hK,hK'⟩ := hr.colors
  obtain ⟨C,hC,hGeom⟩ := ActiveReal.saddle_geometry r 0 hK
  let B := exp (-1-3*((r:ℝ)+2)/2)
  let c := (B*(1/C)^2)/(2^(r+2)*C)
  have hB : 0 < B := exp_pos _
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  filter_upwards [href,hreal,hK',ActiveReal.eventually_regular hr.large hr.normal hr.small 0] with n href hreal hK' hReg
  intro t ht
  let z := href.ref
  let x := q n
  obtain ⟨hw,hnear,hξ,he⟩ := hreal t ht
  have hG := hGeom x z (hr.normal n) hK' (hReg x.a le_rfl).lower (by norm_num : -(0:ℝ) ≤ 0)
  have hlo (i : Fin (r+2)) : 3*z.v i/2 ≤ w n t i := by
    have hn (j : Fin (r+2)) : |(w n t j-z.v j)*width z.v j| ≤ 1/2 := by
      change |(w n t j-(ref n).z.v j)*width (ref n).z.v j| ≤ 1/2
      rw [abs_mul,abs_of_pos ((ref n).z.width_pos j)]
      exact hnear j
    have hp := (neg_le_abs (w n t i-z.v i)).trans (abs_sub_le_slack_of_width z.v (w n t) z.neg hn i)
    linarith only [hp,slack_le z.v i]
  have hVolume := interpolatedCountMean_ge_referenceVolume x.a_le_b z.v (w n t) z.neg hw z.fits hξ.2 hlo ht
  have hColor : (1/C)^2 ≤ exp (w n t (Fin.succ 0)) := by
    have h₁ : 1/C ≤ exp (z.v (Fin.succ 0)) := hG.2.2.2.2.2
    calc
      _ ≤ exp (z.v (Fin.succ 0))^2 := pow_le_pow_left₀ (by positivity) h₁ 2
      _ = exp (2*z.v (Fin.succ 0)) := by rw [pow_two,← exp_add,two_mul]
      _ ≤ _ := exp_le_exp.mpr (by linarith only [hlo (Fin.succ 0),z.neg (Fin.succ 0)])
  have hExp : B*(1/C)^2 ≤ exp (ξ n t+w n t (Fin.succ 0)-3*((r:ℝ)+2)/2) := by
    have hh := mul_le_mul (exp_le_exp.mpr hξ.1) hColor (sq_nonneg _) (exp_pos (ξ n t)).le
    have h' := mul_le_mul_of_nonneg_right hh (exp_pos (-(3*((r:ℝ)+2)/2))).le
    convert h' using 1
    · unfold B
      rw [sub_eq_add_neg,exp_add]
      ring
    · rw [sub_eq_add_neg,exp_add,exp_add]
  rw [he]
  refine le_trans ?_ hVolume
  have hBounds := mul_le_mul hExp hG.1 x.scale_pos.le (exp_pos _).le
  rw [show c*x.scale=(B*(1/C)^2*x.scale)/(2^(r+2)*C) by unfold c; ring]
  rw [div_le_div_iff₀ (mul_pos (by positivity) hC) (by positivity)]
  exact (mul_le_mul_of_nonneg_right hBounds (show 0 ≤ (2:ℝ)^(r+2) by positivity)).trans_eq (by ring)

end
end Foulkes.FixedScale.Transition
