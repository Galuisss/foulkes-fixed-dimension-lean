import Foulkes.FixedScale.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Foulkes.FixedScale.Transition

open Real Filter Topology
open scoped BigOperators
noncomputable section

/-- The ratio of the product scale to the long-coordinate scale. -/
def colorScale {r : ℕ} (x : Configuration r) : ℝ := x.scale/x.aScale

private theorem aScale_pos {r : ℕ} {x : Configuration r} (h : x.Normal) : 0 < x.aScale :=
  div_pos (x.a_pos.trans h.1) x.scale_pos

private theorem aScale_sq_le {r : ℕ} {x : Configuration r} (h : x.Normal) : x.aScale^2 ≤ x.m := by
  unfold Configuration.aScale
  rw [div_pow,div_le_iff₀ (pow_pos x.scale_pos _),pow_two x.m]
  exact mul_le_mul_of_nonneg_left x.m_le_scale_sq (x.a_pos.trans h.1).le

private theorem aScale_le_scale {r : ℕ} (x : Configuration r) : x.aScale ≤ x.scale := by
  unfold Configuration.aScale
  rw [div_le_iff₀ x.scale_pos,← pow_two]
  exact x.m_le_scale_sq

theorem colorScale_eq {r : ℕ} {x : Configuration r} (h : x.Normal) :
    colorScale x = ∏ i : Fin (r+1), max 1 ((x.rows i.succ.succ:ℝ)/x.scale) := by
  have hm : x.scale ≤ x.m := by
    by_contra! hM
    have hr (i : Fin (r+2)) : (x.rows i.succ:ℝ) ≤ x.m := by
      exact_mod_cast x.sorted (Fin.succ_le_succ_iff.mpr (Fin.zero_le i))
    have hs : x.scaleProduct x.scale = 1 := by
      unfold Configuration.scaleProduct
      exact Finset.prod_eq_one fun i _ => max_eq_left ((div_le_iff₀ x.scale_pos).mpr
        (by simpa only [one_mul] using (hr i).trans hM.le))
    rw [← x.scale_eq] at hs
    have h₂ : (2:ℝ) ≤ x.a := by exact_mod_cast x.a_ge_two
    linarith only [h.1, hM, hs, h₂]
  have he := x.scale_eq
  unfold Configuration.scaleProduct at he
  rw [Fin.prod_univ_succ,show max 1 (x.m/x.scale)=x.aScale by
    exact max_eq_right ((le_div_iff₀ x.scale_pos).mpr (by simpa only [one_mul] using hm))] at he
  unfold colorScale
  rw [div_eq_iff (aScale_pos h).ne',mul_comm]
  exact he

theorem one_le_colorScale {r : ℕ} {x : Configuration r} (h : x.Normal) : 1 ≤ colorScale x := by
  rw [colorScale_eq h]
  exact Finset.one_le_prod₀ fun i _ => le_max_left _ _

theorem k_le_scale_mul_colorScale {r : ℕ} {x : Configuration r} (h : x.Normal) :
    x.k ≤ x.scale*colorScale x := by
  rw [colorScale_eq h, mul_comm x.scale]
  apply (div_le_iff₀ x.scale_pos).mp
  apply le_trans (le_max_right _ _)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (0:Fin (r+1)))]
  exact le_mul_of_one_le_left (zero_le_one.trans (le_max_left _ _))
    (Finset.one_le_prod₀ fun _ _ => le_max_left _ _)

/-- The complete width range stays within a quadratic bound in the
horizon and the ratio of the two count scales. -/
theorem width_div_aScale_le {r : ℕ} {x : Configuration r} (h : x.Normal) :
    (x.b:ℝ)/x.aScale ≤ x.hScale + (r+1)*colorScale x^2 := by
  calc
    _ ≤ ((x.a:ℝ)+(r+1)*(x.scale*colorScale x))/x.aScale := by
      apply div_le_div_of_nonneg_right _ (aScale_pos h).le
      exact (x.b_le h).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (k_le_scale_mul_colorScale h) (by positivity : 0 ≤ (r:ℝ)+1)) _)
    _ = _ := by
      unfold Configuration.hScale colorScale
      ring

theorem colorScale_le_of_scale_le {r : ℕ} {x : Configuration r} (h : x.Normal) {C : ℝ}
    (hC : x.scale ≤ C*x.a) : colorScale x ≤ C*x.hScale := by
  unfold colorScale Configuration.hScale
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hC (aScale_pos h).le

/-- The long-coordinate horizon diverges throughout the transition range. -/
theorem hScale_tendsto_atTop {r : ℕ} (s : CaseSequence r) (hn : ∀ n, (s n).Normal)
    (hm : Tendsto (fun n => (s n).m/((s n).a:ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun n => (s n).hScale) atTop atTop := by
  apply tendsto_atTop.mpr
  intro C
  let D := max 1 C
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have he : ∀ᶠ n in atTop, (s n).m/((s n).a:ℝ)^2 < 1/D^2 :=
    hm.eventually_lt_const (by positivity)
  filter_upwards [he] with n h
  let x := s n
  apply (le_max_right 1 C).trans
  apply le_of_not_gt
  intro h'
  have hx : (x.a:ℝ) < D*x.aScale := (div_lt_iff₀ (aScale_pos (hn n))).mp h'
  have hp : ((x.a:ℝ)^2)/D^2 ≤ x.m := by
    rw [← div_pow]
    have hA := (div_lt_iff₀ hD).mpr (mul_comm D x.aScale ▸ hx)
    exact (pow_le_pow_left₀ (by positivity) hA.le 2).trans (aScale_sq_le (hn n))
  change x.m/((x.a:ℝ)^2) < 1/D^2 at h
  have hq := (div_lt_iff₀ (pow_pos x.a_pos _)).mp h
  rw [one_div,inv_mul_eq_div] at hq
  exact hq.not_ge hp

/-- A logarithmic upper bound on the horizon forces both count scales
to dominate (a^{1-epsilon}) for every positive (epsilon). -/
theorem eventually_pow_le_aScale {r : ℕ} (s : CaseSequence r)
    (ha : Tendsto (fun n => (s n).a) atTop atTop) (hn : ∀ n, (s n).Normal)
    (hH : UpperBound (fun n => (s n).hScale) (fun n => log (s n).a))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ((s n).a:ℝ)^(1-ε) ≤ (s n).aScale ∧ ((s n).a:ℝ)^(1-ε) ≤ (s n).scale := by
  obtain ⟨C,hC,h⟩ := hH
  have halim : Tendsto (fun n => ((s n).a:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
  have hlog := ((isLittleO_log_rpow_atTop hε).comp_tendsto halim).bound (show 0 < 1/C by positivity)
  filter_upwards [h,hlog] with n hn₁ hn₂
  let x := s n
  have h₁ : x.hScale ≤ (x.a:ℝ)^ε := by
    change ‖log (x.a:ℝ)‖ ≤ (1/C)*‖(x.a:ℝ)^ε‖ at hn₂
    rw [norm_of_nonneg x.log_a_pos.le,norm_of_nonneg (rpow_nonneg x.a_pos.le _)] at hn₂
    have hlogR : log (x.a:ℝ) ≤ (x.a:ℝ)^ε/C := by
      simpa only [one_div,inv_mul_eq_div] using hn₂
    exact hn₁.trans ((mul_comm _ _).le.trans ((le_div_iff₀ hC).mp hlogR))
  have h₂ : (x.a:ℝ)^(1-ε) ≤ x.aScale := by
    unfold Configuration.hScale at h₁
    rw [rpow_sub x.a_pos, rpow_one,div_le_iff₀ (rpow_pos_of_pos x.a_pos _)]
    exact ((div_le_iff₀ (aScale_pos (hn n))).mp h₁).trans_eq (mul_comm _ _)
  exact ⟨h₂,h₂.trans (aScale_le_scale x)⟩

end
end Foulkes.FixedScale.Transition
