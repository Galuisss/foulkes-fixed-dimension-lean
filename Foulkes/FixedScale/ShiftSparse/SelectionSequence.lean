import Foulkes.FixedScale.ShiftSparse.Selection
import Foulkes.FixedScale.Spatial.LocalLimit
import Foulkes.Transition.Box.SaddleCountScale

namespace Foulkes.FixedScale.ShiftSparse

open Finset Filter Topology Real Parts Spatial Foulkes.Finite

noncomputable section

namespace RoundedCount
variable {r d : ℕ} {σ : Fin (r+2) → ℕ} {i : Fin (r+2)} {L M l m : ℝ}
    (p : RoundedCount (d:=d) σ i L M l m)

def sample : Sample r where
  d := d
  L := youngShifted p.rho
  u := p.u
  n := p.n
  z := ⟨p.z.v,p.z.count,p.z.neg,p.z.strict,p.z.fits,fun j ↦ (p.z.eqs j).trans (by
    simp only [show rowLift σ i ⌊p.t⌋₊ = p.rho from rfl,shiftedLoads,Nat.cast_add,Nat.cast_one])⟩

theorem sample_w : p.sample.w = shiftedLoads p.rho := by
  funext i
  simp only [Sample.w,sample,shiftedLoads,Nat.cast_add,Nat.cast_one]

theorem sample_mean : p.sample.z.countMean = p.z.countMean := rfl

theorem sample_variance : p.sample.z.variance = p.z.variance := rfl

theorem sample_contour : p.sample.z.v = p.z.v := rfl

end RoundedCount

variable {r : ℕ} {d : ℕ → ℕ} {σ : ℕ → Fin (r+2) → ℕ} {i : ℕ → Fin (r+2)}
    {L l m : ℕ → ℝ} {M : ℝ}

/-- The count comparison allows the lifted row to depend on the sequence index. -/
theorem rounded_count_near (p : ∀ t, RoundedCount (d:=d t) (σ t) (i t) (L t) M (l t) (m t))
    (hN : Tendsto (fun t ↦ (p t).n) atTop atTop) (hr : Regime (fun t ↦ (p t).sample) M) :
    Tendsto (fun t ↦ ((p t).z.countMean-(p t).n)/√(p t).z.variance) atTop (𝓝 0) := by
  let E (t : ℕ) := energy (parts (r+2) (d t) 2) (p t).u (p t).z.v (p t).u (p t).y.v
  let F (t : ℕ) := shiftedLoads (p t).rho (i t)
  have hF : Tendsto F atTop atTop := by
    apply tendsto_atTop_mono (f:=fun t ↦ ((p t).n:ℝ)) _ (tendsto_natCast_atTop_atTop.comp hN)
    intro t
    unfold F
    rw [RoundedCount.rho,shiftedLoads_lift]
    simp only [lift,ite_true]
    linarith only [shiftedLoads_pos (σ t) (i t)]
  have hE₀ (t : ℕ) : 0 ≤ E t := energy_nonneg (nonsingleton _ _)
    (p t).z.count (p t).z.neg (p t).y.count (p t).y.neg
  have hE : Tendsto E atTop (𝓝 0) := by
    have hF' := hF.const_mul_atTop (Saddle.sensitivity_pos r M)
    apply squeeze_zero' (Eventually.of_forall hE₀) _ ((tendsto_const_nhds (x:=(16:ℝ))).div_atTop hF')
    filter_upwards [hF'.eventually_ge_atTop 8] with t ht
    let z := (p t).z
    let y := (p t).y
    let j := i t
    have he (k : Fin (r+2)) (hk : k ≠ j) : shiftedLoads (p t).rho k = lift (shiftedLoads (σ t)) j (p t).t k := by
      rw [RoundedCount.rho,shiftedLoads_lift]
      simp only [lift,ite_eq_right (show k ≠ i t from hk),ite_eq_right hk]
    have hw : |shiftedLoads (p t).rho j - lift (shiftedLoads (σ t)) j (p t).t j| ≤ 1 := by
      have h := (p t).rounded_loads j
      exact abs_le.mpr ⟨by linarith only [h.2],by linarith only [h.1]⟩
    exact (z.energy_one_row y he hw).trans
      ((le_mul_of_one_le_left (abs_nonneg _) (show (1:ℝ) ≤ steps z.v j by
        exact_mod_cast steps_pos z.neg j)).trans ((z.one_row y (p t).regular.lower (p t).tilt.1 he hw ht)))
  have h200 := hE.const_mul 200
  rw [mul_zero] at h200
  have hB := (hE.mul_const (1+Saddle.varianceRatio r M)).sqrt
  rw [zero_mul,sqrt_zero] at hB
  have hMY : Tendsto (fun t ↦ ((p t).z.countMean-(p t).y.countMean) / √(p t).z.variance)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hB
    filter_upwards [h200.eventually (ge_mem_nhds (Saddle.sensitivity_pos r M))] with t ht
    let z := (p t).z
    let y := (p t).y
    have hc := z.variance_close y (p t).regular (p t).tilt.1 ht
    have hp := z.variance_pos
    have hq := y.variance_pos
    rw [Real.norm_eq_abs,← sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _),sq_abs,div_pow,
      sq_sqrt hp.le,sq_sqrt (mul_nonneg (hE₀ t) (add_nonneg zero_le_one (Saddle.varianceRatio_pos r M).le)),
      div_le_iff₀ hp]
    exact ((div_le_iff₀ (add_pos hp hq)).mp (z.mean_change y)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith only [hc]) (hE₀ t))
  have hV : Tendsto (fun t ↦ (p t).z.variance) atTop atTop := by simpa only [RoundedCount.sample_variance] using hr.variance_grows
  have hfloor : Tendsto (fun t ↦ ((p t).t-(p t).n) / √(p t).z.variance) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_sqrt_atTop.comp hV))
    · exact Eventually.of_forall fun t ↦ div_nonneg (p t).rounded_diff.1 (sqrt_nonneg _)
    · exact Eventually.of_forall fun t ↦ div_le_div_of_nonneg_right (p t).rounded_diff.2.le (sqrt_nonneg _)
  have hh := hMY.add hfloor
  simp only [zero_add] at hh
  apply hh.congr fun t ↦ ?_
  rw [← add_div,(p t).mean]
  congr 1
  ring

end
end Foulkes.FixedScale.ShiftSparse
