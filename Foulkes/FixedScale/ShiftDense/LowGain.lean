import Foulkes.FixedScale.ShiftDense.LowWindow
import Foulkes.FixedScale.ShiftSparse.Loss

namespace Foulkes.FixedScale.ShiftDense
open Finset Filter Topology Real Foulkes.Finite Parts Spatial ShiftSparse
noncomputable section
variable {r : ℕ}

open Route
def saving (r : ℕ) (κ : ℝ) := quota r κ/(8*widthFactor r)
theorem saving_pos (r : ℕ) {κ : ℝ} (hk : 0 < κ) : 0 < saving r κ :=
  div_pos (quota_pos _ hk) (mul_pos (by norm_num) (widthFactor_pos _))

variable {s : CaseSequence r} {κ C : ℝ} (h : DenseRegime s κ C) (p : ∀ t, Route (s t))
    (q : ∀ t, (p t).Pick)

include h in
theorem near_charge {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∀ᶠ t in atTop, -(q t).z.v (p t).i ≤ (1+ε)*(-(q t).z.v 0) := by
  have hp := mul_pos he (Saddle.sensitivity_pos r 1)
  have hl := (h.m_over_a.const_mul_atTop hp).eventually_ge_atTop (256*(r+2:ℝ))
  filter_upwards [hl,h.room] with t ht hr
  apply (q t).z.near_load (Fin.zero_le _) (q t).regular.lower (q t).tilt.1 he.le he'
  have hu := (p t).head_gap ((p t).picked_mem (q t))
  have hw := ((p t).head_pick (q t) hr).1
  rw [← (p t).picked_load (q t)] at hu
  rw [← mul_div_assoc,le_div_iff₀ (s t).a_pos] at ht
  have ha : (2:ℝ) ≤ (s t).a := by exact_mod_cast (s t).a_ge_two
  change 64*(shiftedLoads (q t).rho 0-shiftedLoads (q t).rho (p t).i) ≤
    ε*(Saddle.sensitivity r 1*shiftedLoads (q t).rho 0)
  linarith only [hu,ht,mul_le_mul_of_nonneg_left hw hp.le,
    mul_le_mul_of_nonneg_left ha (by positivity : (0:ℝ) ≤ r+2)]

theorem horizontal_weight {n : ℕ} {μ σ : Fin (r+2) → ℕ} (hs : Horizontal μ σ n)
    {v : Fin (r+2) → ℝ} (hv : Antitone v) :
    (∑ i, (-v i)*(σ i:ℝ)) + n*(-v 0) ≤ ∑ i, (-v i)*(μ i:ℝ) := by
  have ht : (∑ i, ((μ i:ℝ)-(σ i:ℝ))) = n := by
    rw [sum_sub_distrib,sub_eq_iff_eq_add',← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_add]
    exact congrArg Nat.cast hs.size.symm
  rw [← le_sub_iff_add_le',← sum_sub_distrib,← ht,sum_mul]
  apply sum_le_sum
  intro i _
  rw [← mul_sub,mul_comm _ (-v 0)]
  exact mul_le_mul_of_nonneg_right (neg_le_neg (hv (Fin.zero_le i)))
    (sub_nonneg.mpr (Nat.cast_le.mpr (hs.below i)))

theorem route_charge {x : Configuration r} (p : Route x) (q : p.Pick) (v : Fin (r+2) → ℝ) :
    (∑ i, (-v i)*(q.rho i:ℝ)) + (((x.a:ℝ)+1)-(q.n:ℝ))*(-v p.i) =
      ∑ i, (-v i)*(rows x i:ℝ) := by
  have hh (n : ℕ) : (∑ i, (-v i)*(rowLift p.σ p.i n i:ℝ)) =
      (∑ i, (-v i)*(p.σ i:ℝ)) + n*(-v p.i) := by
    simp only [rowLift,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,mul_add,sum_add_distrib,
      mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,mul_comm (-v p.i)]
  rw [RoundedCount.rho,hh,← p.full,hh]
  push_cast;ring

include h in
theorem picked_head_gain :
    ∀ᶠ t in atTop, saving r κ*(s t).hScale ≤
      (quota r κ/2)*((s t).a:ℝ)*(-(q t).z.v 0) := by
  have hk := quota_pos r h.pos
  have hf := widthFactor_pos r
  filter_upwards [h.room] with t ht
  have hw : width (q t).z.v 0 ≤ 4*widthFactor r*(s t).aScale :=
    (((p t).widths (q t)).2 0).trans ((mul_le_mul_of_nonneg_left
      ((p t).picked_A (q t) ht).2 hf.le).trans_eq (by ring))
  have hv := neg_pos.mpr ((q t).z.neg 0)
  have hs : 1 ≤ 4*widthFactor r*(s t).aScale*(-(q t).z.v 0) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw hv.le)
    exact (one_le_inv_mul₀ (slack_pos (q t).z.neg 0)).mpr (slack_le _ _)
  have ha := (s t).a_pos
  have hb := A_pos ht.normal
  rw [saving,Configuration.hScale]
  field_simp
  linarith only [hs]

include h in
theorem picked_gain :
    ∀ᶠ t in atTop, ∀ (j : ℕ) (σ : Fin (r+2) → ℕ), (s t).a ≤ j →
      Horizontal (rows (s t)) σ (j+1) →
      objective (parts (r+2) (s t).a 2) 0 (shiftedLoads σ) (q t).z.v +
        saving r κ*(s t).hScale ≤
      objective (parts (r+2) (s t).a 2) 0 (shiftedLoads (q t).rho) (q t).z.v := by
  have hk := quota_pos r h.pos
  have he : quota r κ/4 ≤ 1 := (div_le_self hk.le (by norm_num)).trans (min_le_left _ _)
  filter_upwards [picked_head_gain h p q,picked_quota h p q,
    near_charge h p q (div_pos hk (by norm_num)) he] with t ht hn hh j σ hj hσ
  have hv := (neg_pos.mpr ((q t).z.neg 0)).le
  have ha : 1 ≤ ((s t).a:ℝ) := by
    exact_mod_cast (show 1 ≤ (s t).a by have := (s t).a_ge_two;omega)
  have hc : ((q t).n:ℝ) ≤ (s t).a+1 := by exact_mod_cast (p t).picked_upper (q t)
  have hu := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hc)
  have hm := horizontal_weight hσ (q t).z.strict.antitone
  have hr := route_charge (p t) (q t) (q t).z.v
  rw [objective_shiftedLoads,objective_shiftedLoads]
  push_cast at hm
  linarith only [ht,hu,hm,hr,mul_le_mul_of_nonneg_right hn hv,
    mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hj) hv,
    mul_le_mul_of_nonneg_right ha (mul_nonneg hk.le hv),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (q t).n) (mul_nonneg hk.le hv)]
end
end Foulkes.FixedScale.ShiftDense
