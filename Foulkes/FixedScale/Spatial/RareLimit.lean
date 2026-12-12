import Foulkes.FixedScale.Spatial.Rare

namespace Foulkes.FixedScale.Spatial
open Finset Real Filter Topology Saddle
noncomputable section
variable {r : ℕ} {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ}
    {i j : Fin (r+2)} {M : ℝ}

theorem Profile.frozen_weight (h : Profile s B L) (hi : i ∈ B) (t) :
    (s t).w i = (L i:ℝ)+1 := by rw [Sample.w,h.frozen i hi t]

def Profile.bound (M : ℝ) (n : ℕ) (r : ℕ) := lowerConstant r M*((n:ℝ)+1)

theorem Profile.amount_le (h : Profile s B L) (hr : Regime s M) (hi : i ∈ B) :
    ∀ᶠ t in atTop, amount (s t).z.v i ≤ bound M (L i) r := by
  filter_upwards [hr.regular] with t ht
  refine ((s t).z.amount_le ht.1 ht.2 i).trans
    (mul_le_mul_of_nonneg_left ?_ (lowerConstant_pos _ _).le)
  rw [mass,h.frozen i hi t]
  exact div_le_self (by positivity) (width_ge (s t).z.neg _)

theorem Profile.radius_zero (h : Profile s B L) (hr : Regime s M) (hi : i ∈ B) :
    Tendsto (fun t => exp ((s t).z.v i)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => (exp_pos _).le) ?_
    ((tendsto_const_nhds (x:=bound M (L i) r)).div_atTop hr.volume_grows)
  exact (h.amount_le hr hi).mono fun t ht => (le_div_iff₀ (s t).z.volume_pos).mpr ht

theorem Profile.radius_base (h : Profile s B L) (hr : Regime s M) (hi : i ∈ B) :
    Tendsto (fun t => exp ((s t).z.v i)*(s t).z.rareBase) atTop (𝓝 ((L i:ℝ)+1)) := by
  have he := h.radius_zero hr hi
  have hu := (((he.const_mul 4).mul (h.width_one hr hi)).mul_const (bound M (L i) r)).add
    (he.mul_const ((L i:ℝ)+1))
  simp only [mul_zero,zero_mul,add_zero] at hu
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' _ hu
  filter_upwards [he.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    h.amount_le hr hi] with t ht hh
  rw [Real.norm_eq_abs,abs_sub_comm,← h.frozen_weight hi t]
  refine ((s t).z.rare_load i ht).trans ?_
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left hh
      (mul_nonneg (by positivity) ((s t).z.width_pos _).le)
  · exact le_rfl

theorem Profile.radius_ratio (h : Profile s B L) (hr : Regime s M)
    (hi : i ∈ B) (hj : j ∈ B) :
    Tendsto (fun t => exp ((s t).z.v j)/exp ((s t).z.v i)) atTop
      (𝓝 (((L j:ℝ)+1)/((L i:ℝ)+1))) := by
  have he := h.radius_base hr hi
  apply ((h.radius_base hr hj).div he (by positivity)).congr'
  filter_upwards [he.eventually (lt_mem_nhds (by positivity : 0 < (L i:ℝ)+1))] with t ht
  rw [Pi.div_apply,mul_div_mul_right _ _ (right_ne_zero_of_mul (ne_of_gt ht))]

theorem Profile.cross_zero (h : Profile s B L) (hr : Regime s M)
    (hi : i ∉ B) (hj : j ∈ B) :
    Tendsto (fun t => exp ((s t).z.v j)/exp ((s t).z.v i)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_
    ((tendsto_const_nhds (x:=2*bound M (L j) r)).div_atTop (h.mass_grows hr hi))
  filter_upwards [h.amount_le hr hj] with t ht
  rw [← mul_div_mul_right _ _ (s t).z.volume_pos.ne']
  change amount (s t).z.v j / amount (s t).z.v i ≤ _
  rw [div_le_div_iff₀ (amount_pos (s t).z.neg _) ((s t).z.mass_pos _)]
  have hmul := mul_le_mul ht ((s t).z.mass_le i) ((s t).z.mass_pos i).le
    ((amount_pos (s t).z.neg _).le.trans ht)
  linarith only [hmul]

end
end Foulkes.FixedScale.Spatial
