import Foulkes.FixedScale.Spatial.Variance

namespace Foulkes.FixedScale.Spatial.Saddle
open Finset Real Filter Topology
noncomputable section
variable {r d : ℕ} {w f : Fin (r+2) → ℝ} {u M : ℝ} {i : Fin (r+2)}
    (z : Saddle d w u) (y : Saddle d f u)

theorem energy_one_row (he : ∀ j, j ≠ i → w j = f j) (hw : |w i-f i| ≤ 1) :
    energy (parts (r+2) d 2) u z.v u y.v ≤ |z.v i-y.v i| := by
  simp only [energy_eq,sub_self,zero_mul,zero_add,z.eqs,y.eqs]
  rw [sum_eq_single i]
  · exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) hw)
  · intro j _ h; rw [he _ h,sub_self,mul_zero]
  · simp

/-- A shift by at most one in one load moves that coordinate by
O(1/wᵢ) even after multiplication by its full geometric width. -/
theorem one_row (hl : 2^(r+3) < w 0) (hm : -M ≤ u)
    (he : ∀ j, j ≠ i → w j = f j) (hw : |w i-f i| ≤ 1)
    (hi : 8 ≤ sensitivity r M * w i) :
    (steps z.v i:ℝ)*|z.v i-y.v i| ≤ 16/(sensitivity r M*w i) := by
  have h₁ := z.compare_energy y hl hm i
  have h₂ := z.energy_one_row y he hw
  have hp : 0 < sensitivity r M * w i := by linarith
  let D := |z.v i-y.v i|
  have hn : 0 ≤ D := abs_nonneg _
  have hs : 0 ≤ (steps z.v i:ℝ) := Nat.cast_nonneg _
  rcases hn.eq_or_lt with ht|ht
  · change _ * D ≤ _
    rw [← ht,mul_zero]; positivity
  have hu : z.support M i * (steps z.v i:ℝ) * ((steps z.v i:ℝ)*D) ≤
      8+4*((steps z.v i:ℝ)*D) := by
    apply le_of_mul_le_mul_right _ ht
    unfold D
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂
      (add_nonneg (by norm_num : (0:ℝ) ≤ 4) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
        (mul_nonneg hs (abs_nonneg (z.v i-y.v i)))))]
  change _*D ≤ _
  rw [le_div_iff₀ hp]
  have hd := mul_nonneg hs hn
  linarith only [hu,mul_le_mul_of_nonneg_right (z.support_lower M i) hd,mul_le_mul_of_nonneg_right hi hd]

theorem mean_one_row (hl : 2^(r+3) < w 0) (hm : -M ≤ u)
    (he : ∀ j, j ≠ i → w j = f j) (hw : |w i-f i| ≤ 1)
    (hi : 8 ≤ sensitivity r M * w i) :
    (z.countMean-y.countMean)^2 / (z.variance+y.variance) ≤ 16/(sensitivity r M*w i) :=
  (z.mean_change y).trans ((z.energy_one_row y he hw).trans
    ((le_mul_of_one_le_left (abs_nonneg _) (show (1:ℝ) ≤ steps z.v i by
      exact_mod_cast steps_pos z.neg i)).trans (z.one_row y hl hm he hw hi)))

variable {D : ℕ → ℕ} {W F : ℕ → Fin (r+2) → ℝ} {U : ℕ → ℝ}

theorem rounding_error (Z : ∀ t, Saddle (D t) (W t) (U t))
    (Y : ∀ t, Saddle (D t) (F t) (U t))
    (hl : ∀ᶠ t in atTop, 2^(r+3) < W t 0) (hm : ∀ᶠ t in atTop, -M ≤ U t)
    (he : ∀ᶠ t in atTop, ∀ j, j ≠ i → W t j = F t j)
    (hw : ∀ᶠ t in atTop, |W t i-F t i| ≤ 1) (hi : Tendsto (fun t => W t i) atTop atTop) :
    Tendsto (fun t => ((Z t).countMean-(Y t).countMean)^2 /
          ((Z t).variance+(Y t).variance)) atTop (𝓝 0) := by
  have ht := hi.const_mul_atTop (sensitivity_pos r M)
  apply squeeze_zero' _ _ ((tendsto_const_nhds (x:=(16:ℝ))).div_atTop ht)
  · exact Eventually.of_forall fun t => div_nonneg (sq_nonneg _)
      (add_pos (Z t).variance_pos (Y t).variance_pos).le
  filter_upwards [hl,hm,he,hw,ht.eventually (eventually_ge_atTop 8)] with t h₁ h₂ h₃ h₄ h₅
  exact (Z t).mean_one_row (Y t) h₁ h₂ h₃ h₄ h₅

end
end Foulkes.FixedScale.Spatial.Saddle
