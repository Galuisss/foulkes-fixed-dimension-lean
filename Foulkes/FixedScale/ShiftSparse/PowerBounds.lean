import Foulkes.FixedScale.ShiftSparse.Configuration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Foulkes.FixedScale.ShiftSparse

open Finset Filter Topology Real Parts Spatial

noncomputable section

def headExponent (r : ℕ) : ℝ := (2*((r:ℝ)+3))⁻¹

theorem headExponent_pos (r : ℕ) : 0 < headExponent r := by unfold headExponent; positivity

theorem rpow_quarter_lt_of_cube {a k : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (h : k^2 ≤ a^3) :
    k ≤ a^(3/2:ℝ) := by
  rw [← sq_le_sq₀ hk (rpow_nonneg ha.le _),← rpow_natCast (a^(3/2:ℝ)) 2, ← rpow_mul ha.le]
  norm_num [rpow_ofNat]
  exact h

theorem head_ratio_power_bounds {r : ℕ} {a W A J D : ℝ}
    (ha : 0 < a) (hJ : 0 < J) (hA : 0 ≤ A) (hsize : J^2 ≤ a) (hD : D ≤ a^(1/4:ℝ))
    (hW₁ : a ≤ J*W) (hW₂ : W ≤ D*a^(3/2:ℝ)) (hpow₁ : W ≤ A^(r+3))
    (hpow₂ : A^2 ≤ W) : a^(headExponent r) ≤ A ∧ A ≤ a^(7/8:ℝ) := by
  have h₁ : J ≤ a^(1/2:ℝ) := by
    rw [← sq_le_sq₀ hJ.le (rpow_nonneg ha.le _),← rpow_natCast (a^(1/2:ℝ)) 2,← rpow_mul ha.le]
    simpa using hsize
  have hW₀ : 0 ≤ W := (div_pos ha hJ).le.trans ((div_le_iff₀ hJ).mpr (by linarith only [hW₁]))
  have h₂ : a^(1/2:ℝ) ≤ W := by
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos ha (1/2:ℝ))
    rw [← rpow_add ha]
    norm_num
    exact hW₁.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right h₁ hW₀)
  have hR : (headExponent r)*((r+3:ℕ):ℝ) = 1/2 := by
    unfold headExponent
    push_cast
    field_simp
  refine ⟨?_,?_⟩
  · rw [← pow_le_pow_iff_left₀ (rpow_nonneg ha.le _) hA (by positivity : r+3 ≠ 0),
      ← rpow_natCast (a^(headExponent r)) (r+3),← rpow_mul ha.le,hR]
    exact h₂.trans hpow₁
  · rw [← sq_le_sq₀ hA (rpow_nonneg ha.le _),← rpow_natCast (a^(7/8:ℝ)) 2,← rpow_mul ha.le]
    calc
      _ ≤ W := hpow₂
      _ ≤ D*a^(3/2:ℝ) := hW₂
      _ ≤ a^(1/4:ℝ)*a^(3/2:ℝ) := mul_le_mul_of_nonneg_right hD (rpow_nonneg ha.le _)
      _ = _ := by rw [← rpow_add ha]; norm_num

def countSpeed (a : ℝ) := (log a)^(1/4:ℝ)

theorem countSpeed_tendsto {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun t ↦ countSpeed (a t)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp (tendsto_log_atTop.comp ha)

theorem log_div_power_zero {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun t ↦ log (a t)/(a t)^h) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hh).tendsto_div_nhds_zero.comp ha

theorem log_power_div_power_zero {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) {h p : ℝ} (hh : 0 < h) :
    Tendsto (fun t ↦ (log (a t))^p/(a t)^h) atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop p hh).tendsto_div_nhds_zero.comp ha

end
end Foulkes.FixedScale.ShiftSparse
