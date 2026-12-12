import Foulkes.FixedScale.Spatial.Comparable

namespace Foulkes.FixedScale.Spatial.Saddle
open Finset Real Filter Topology
noncomputable section
variable {r d : ℕ} {w f : Fin (r+2) → ℝ} {u M : ℝ} (z : Saddle d w u) (y : Saddle d f u)

theorem width_control {x E p : ℝ} (hp : 0 < p) (he : 200*E ≤ p)
    (hx : p*x^2 ≤ 2*E*(4+2*x)) : x ≤ 1/4 := by
  by_contra! h
  have ht := mul_le_mul_of_nonneg_right he (show 0 ≤ 4+2*x by linarith)
  linarith only [hp,hx,ht,mul_nonneg hp.le (sq_nonneg (x-1/4)),
    mul_lt_mul_of_pos_left h hp]

theorem variance_close (h : Regular d w M) (hm : -M ≤ u)
    (he : 200*energy (parts (r+2) d 2) u z.v u y.v ≤ sensitivity r M) :
    y.variance ≤ varianceRatio r M * z.variance := by
  apply z.variance_inflate h.lower hm
  intro j
  have ht := width_control (z.support_pos M j) (he.trans (z.support_uniform h.positive M j))
    (z.compare_energy y h.lower hm j)
  have hl := mul_le_mul_of_nonneg_right (le_steps z.neg j) (abs_nonneg (z.v j-y.v j))
  have hn := slack_pos z.neg j
  have hu : |z.v j-y.v j| ≤ slack z.v j / 2 := by
    have hb : width z.v j * |z.v j-y.v j| ≤ 1/2 := by linarith only [ht,hl]
    change (slack z.v j)⁻¹ * _ ≤ _ at hb
    rw [inv_mul_le_iff₀ hn] at hb
    linarith only [hb]
  unfold inflate; linarith only [hu,neg_le_abs (z.v j-y.v j)]

variable {D : ℕ → ℕ} {W F : ℕ → Fin (r+2) → ℝ} {U : ℕ → ℝ} {i : Fin (r+2)}

theorem energy_rounding (Z : ∀ t, Saddle (D t) (W t) (U t))
    (Y : ∀ t, Saddle (D t) (F t) (U t))
    (hl : ∀ᶠ t in atTop, 2^(r+3) < W t 0) (hm : ∀ᶠ t in atTop, -M ≤ U t)
    (he : ∀ᶠ t in atTop, ∀ j, j ≠ i → W t j = F t j)
    (hw : ∀ᶠ t in atTop, |W t i-F t i| ≤ 1) (hi : Tendsto (fun t => W t i) atTop atTop) :
    Tendsto (fun t => energy (parts (r+2) (D t) 2) (U t) (Z t).v (U t) (Y t).v) atTop (𝓝 0) := by
  have ht := hi.const_mul_atTop (sensitivity_pos r M)
  apply squeeze_zero' _ _ ((tendsto_const_nhds (x:=(16:ℝ))).div_atTop ht)
  · exact Eventually.of_forall fun t => energy_nonneg (nonsingleton _ _) (Z t).count
      (Z t).neg (Y t).count (Y t).neg
  filter_upwards [hl,hm,he,hw,ht.eventually (eventually_ge_atTop 8)] with t h₁ h₂ h₃ h₄ h₅
  exact ((Z t).energy_one_row (Y t) h₃ h₄).trans
    ((le_mul_of_one_le_left (abs_nonneg _) (show (1:ℝ) ≤ steps (Z t).v i by
      exact_mod_cast steps_pos (Z t).neg i)).trans ((Z t).one_row (Y t) h₁ h₂ h₃ h₄ h₅))

/-- With fixed count tilt, rounding the spatial prescription in one growing
row moves the mean by little-oh of the original count standard deviation. -/
theorem rounded_mean (Z : ∀ t, Saddle (D t) (W t) (U t))
    (Y : ∀ t, Saddle (D t) (F t) (U t))
    (hr : ∀ᶠ t in atTop, Regular (D t) (W t) M) (hm : ∀ᶠ t in atTop, -M ≤ U t)
    (he : ∀ᶠ t in atTop, ∀ j, j ≠ i → W t j = F t j)
    (hw : ∀ᶠ t in atTop, |W t i-F t i| ≤ 1) (hi : Tendsto (fun t => W t i) atTop atTop) :
    Tendsto (fun t => ((Z t).countMean-(Y t).countMean) / √((Z t).variance)) atTop (𝓝 0) := by
  have ht := energy_rounding Z Y (hr.mono fun _ h => h.lower) hm he hw hi
  have hv := ht.const_mul 200
  rw [mul_zero] at hv
  have hu := (ht.mul_const (1+varianceRatio r M)).sqrt
  rw [zero_mul,sqrt_zero] at hu
  apply squeeze_zero_norm' _ hu
  filter_upwards [hr,hm,hv.eventually (ge_mem_nhds (sensitivity_pos r M))] with t h₁ h₂ h₃
  have hp := (Z t).variance_pos
  have hq := (Y t).variance_pos
  have hc := (Z t).variance_close (Y t) h₁ h₂ h₃
  have hn := energy_nonneg (nonsingleton (r+2) (D t)) (Z t).count (Z t).neg (Y t).count (Y t).neg
  rw [Real.norm_eq_abs,← sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _),sq_abs,div_pow,
    sq_sqrt hp.le,sq_sqrt (mul_nonneg hn (add_nonneg zero_le_one (varianceRatio_pos r M).le)),
    div_le_iff₀ hp]
  exact ((div_le_iff₀ (add_pos hp hq)).mp ((Z t).mean_change (Y t))).trans
    (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (by linarith only [hc]) hn)

end
end Foulkes.FixedScale.Spatial.Saddle
