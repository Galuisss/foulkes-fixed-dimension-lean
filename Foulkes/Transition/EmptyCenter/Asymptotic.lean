import Foulkes.Transition.EmptyCenter.Rates
import Foulkes.Transition.EmptyTaylor.Reference

namespace Foulkes.FixedScale.Transition.EmptyCenter

open Real Filter Topology Spatial Spatial.Saddle
noncomputable section

variable {r : ℕ}

/-- The volume and both head scales absorb an arbitrary small positive
power of the left degree. -/
theorem eventually_reference_scale_lower (q : CaseSequence r) (x : ℕ → Sample r)
    (ha : Tendsto (fun n => (q n).a) atTop atTop) (hn : ∀ n, (q n).Normal)
    (hH : UpperBound (fun n => (q n).hScale) (fun n => log (q n).a))
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hgeom : ∀ᶠ n in atTop,
      (q n).aScale ≤ C*width (x n).z.v 0 ∧ width (x n).z.v 0 ≤ C*(q n).aScale ∧
        (q n).scale ≤ C*volume (x n).z.v ∧ (q n).m ≤ (x n).w 0) :
    ∀ᶠ n in atTop, ((q n).a:ℝ)^(1-c) ≤ volume (x n).z.v ∧
      ((q n).a:ℝ)^(1-c) ≤ width (x n).z.v 0 ∧ ((q n).a:ℝ)^(1-c) ≤ (x n).z.mass 0 := by
  have ha' : Tendsto (fun n => ((q n).a:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
  have habs := ((tendsto_rpow_atTop (half_pos hc)).comp ha').eventually_ge_atTop C
  filter_upwards [hgeom,habs,eventually_pow_le_aScale q ha hn hH (half_pos hc)]
    with n hgeom habs hscale
  let a : ℝ := (q n).a
  let A := (q n).aScale
  have hA : 0 < A := (rpow_pos_of_pos (q n).a_pos _).trans_le hscale.1
  have hW := (x n).z.width_pos 0
  have hAsq : A^2 ≤ (q n).m := by
    unfold A Configuration.aScale
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos (q n).scale_pos),pow_two (q n).m]
    exact mul_le_mul_of_nonneg_left (q n).m_le_scale_sq (Nat.cast_nonneg _)
  have hMass : A ≤ C*(x n).z.mass 0 := by
    change A ≤ C*((x n).w 0/width (x n).z.v 0)
    rw [← mul_div_assoc,le_div_iff₀ hW]
    exact ((mul_le_mul_of_nonneg_left hgeom.2.1 hA.le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (hAsq.trans hgeom.2.2.2) hC.le)
  have hsmall : C*a^(1-c) ≤ a^(1-c/2) := by
    have h := mul_le_mul_of_nonneg_right habs (rpow_nonneg (q n).a_pos.le (1-c))
    change C*a^(1-c) ≤ a^(c/2)*a^(1-c) at h
    rw [← rpow_add (q n).a_pos] at h
    convert h using 2
    ring
  refine ⟨?_,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ hC
  · exact hsmall.trans (hscale.2.trans hgeom.2.2.1)
  · exact hsmall.trans (hscale.1.trans hgeom.1)
  · exact hsmall.trans (hscale.1.trans hMass)

/-- The whole coefficient of the squared reference angle is small uniformly
over the interpolation parameter. -/
theorem eventually_centerCost_le_power (q : CaseSequence r) (x : ℕ → Sample r)
    (s₀ : ℕ → ℝ → ℝ) (e : ℕ → ℝ)
    (ha : Tendsto (fun n => (q n).a) atTop atTop) (hn : ∀ n, (q n).Normal)
    (hScale : UpperBound (fun n => (q n).scale) (fun n => (q n).a))
    (hH : UpperBound (fun n => (q n).hScale) (fun n => log (q n).a))
    {C c D γ : ℝ} (hC : 0 < C) (hc : 0 < c) (hc' : c ≤ 1/3) (hγ : 0 < γ)
    (hcshell : 64*c ≤ D) (hcaxis : 16*c ≤ D*γ)
    (hgeom : ∀ᶠ n in atTop,
      (q n).aScale ≤ C*width (x n).z.v 0 ∧ width (x n).z.v 0 ≤ C*(q n).aScale ∧
        (q n).scale ≤ C*volume (x n).z.v ∧ (q n).m ≤ (x n).w 0)
    (href : ∀ᶠ n in atTop, (x n).d = (q n).a ∧ -1/2 ≤ (x n).z.v 0 ∧
      D*log (q n).a ≤ -(x n).z.v 0*((q n).a:ℝ))
    (hsmall : ∀ᶠ n in atTop, e n ≤ ((q n).a:ℝ)^(-(8*c)))
    (hs : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1, s₀ n t ≤ (1-γ)*((q n).a:ℝ)) :
    ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1,
      centerCost (x n) (q n).b (e n) (axisRadius (x n) (q n).a (s₀ n t))
        (axisOccupationBound (q n).b) ≤ rateConstant r*((q n).a:ℝ)^(-(2*c)) := by
  filter_upwards [href,hsmall,hs,eventually_reference_scale_lower q x ha hn hH hC hc hgeom,
    EmptyTaylor.eventually_degree_power q ha hn hScale hH hc] with n href he hs hgeom hb t ht
  have ha₁ : 1 ≤ ((q n).a:ℝ) := by exact_mod_cast ((by decide : 1 ≤ 2).trans (q n).a_ge_two)
  have hp := mul_le_mul_of_nonneg_right hcshell (q n).log_a_pos.le
  exact centerCost_le_power (x n) (q n).b ha₁ hc.le hc' he
    (axisRadius_le_power (x n) (q n).a (q n).a_pos hγ hcaxis href.2.2 (q n).log_a_pos.le (hs t ht))
    (shellDecay_le_power (x n) (q n).a href.1 (q n).a_pos href.2.1 (hp.trans href.2.2))
    hb hgeom.1 hgeom.2.1 hgeom.2.2

end
end Foulkes.FixedScale.Transition.EmptyCenter
