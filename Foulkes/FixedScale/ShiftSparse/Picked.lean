import Foulkes.FixedScale.ShiftSparse.PickSequence
import Foulkes.FixedScale.ShiftSparse.Local

namespace Foulkes.FixedScale.ShiftSparse

open Finset Filter Topology Real Parts Spatial Foulkes.Finite

noncomputable section

namespace RoundedCount
variable {r d : ℕ} {σ : Fin (r+2) → ℕ} {i : Fin (r+2)} {L M l m : ℝ}
    (p : RoundedCount (d:=d) σ i L M l m)

def A : ℝ := shiftedLoads p.rho 0/p.scale

theorem A_pos : 0 < p.A :=
  div_pos (zero_lt_one.trans_le (shiftedLoads_pos _ _)) p.scale_spec.pos

theorem tilt_mul_width_scale (hL : 0 < L) : L/2 ≤ (-p.u)*p.A ∧ (-p.u)*p.A ≤ 2*L := by
  let W := shiftedLoads p.rho 0
  let U := lift (shiftedLoads σ) i p.t 0
  let R := p.scale
  let T := p.realScale
  have hW : 1 ≤ W := shiftedLoads_pos _ _
  have hW₀ : 0 < W := zero_lt_one.trans_le hW
  have hU : 0 < U := hW₀.trans_le (p.rounded_loads 0).1
  have hR : 0 < R := p.scale_spec.pos
  have hT : 0 < T := p.realScale_spec.pos
  have hWR := (p.rounded_loads 0).1
  have hWR' : U ≤ 2*W := by linarith only [(p.rounded_loads 0).2,hW]
  have hRT := p.scale_comparison.1
  have hRT' := p.scale_comparison.2
  have hξ : -p.u = L*T/U := by
    unfold u adaptiveTilt realScale at *
    rw [max_eq_right p.nonneg]
    change -(-L*T/U) = L*T/U
    ring
  rw [hξ]
  change L/2 ≤ (L*T/U)*(W/R) ∧ (L*T/U)*(W/R) ≤ 2*L
  rw [← mul_div_mul_comm,le_div_iff₀ (mul_pos hU hR),div_le_iff₀ (mul_pos hU hR)]
  have he₁ := mul_le_mul (show U ≤ 2*W from hWR') hRT hR.le (by positivity : 0 ≤ 2*W)
  have he₂ := mul_le_mul hWR hRT' hT.le hU.le
  constructor
  · have he := mul_le_mul_of_nonneg_left he₁ hL.le
    linarith only [he]
  · have he := mul_le_mul_of_nonneg_left he₂ hL.le
    linarith only [he]

theorem tilt_neg (hL : 0 < L) : p.u < 0 := by
  have he := p.tilt_mul_width_scale hL
  have hu : 0 < (-p.u)*p.A := (div_pos hL (by norm_num)).trans_le he.1
  exact neg_pos.mp (pos_of_mul_pos_left hu p.A_pos.le)

end RoundedCount

variable {r : ℕ} {x : ℕ → Configuration r} {j : ℕ → ℕ}

/-- The chosen integer contours have the admissible coefficient window of
the actual joint local inversion theorem. -/
theorem picked_window (p : ∀ n, RowPlan (x n) (j n)) (q : ∀ n, (p n).Pick 1)
    (ha : Tendsto (fun n ↦ (x n).a) atTop atTop)
    (hR : Tendsto (fun n ↦ (x n).scale/((x n).a:ℝ)) atTop (𝓝 0))
    (hRows : ∃ J D : ℝ, 1 ≤ J ∧ 1 ≤ D ∧
      ∀ᶠ n in atTop, ((x n).a:ℝ) ≤ J*(x n).k ∧ (x n).m+(r+2:ℝ) ≤ D*(x n).k) :
    Regime (fun n ↦ (q n).sample) 1 ∧ CountWindow (fun n ↦ (q n).sample) true ∧
      Tendsto (fun n ↦ width (q n).z.v 0 * log (x n).a / ((x n).a:ℝ)) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, (q n).sample.w 0 ≤ ((x n).a:ℝ)^2) := by
  unfold RowPlan.Pick at q
  have hGeo := eventual_comparable_geometry x j p ha hR hRows
  obtain ⟨J,D,hJ,hD,hrows⟩ := hRows
  let a (n : ℕ) : ℝ := (x n).a
  let f := Saddle.floorConstant r 1
  let b := 1+Saddle.lowerConstant r 1*(2:ℝ)^(r+2)
  let v := Saddle.volumeConstant r 1
  have hf : 0 < f := Saddle.floorConstant_pos r 1
  have hb : 0 < b := by unfold b; have := Saddle.lowerConstant_pos r 1; positivity
  have hv : 0 < v := Saddle.volumeConstant_pos r 1
  have ha' : Tendsto a atTop atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  have hk : Tendsto (fun n ↦ (x n).k) atTop atTop := tendsto_atTop_mono' (f₁:=fun n ↦ a n/J) atTop
    (hrows.mono fun n h ↦ (div_le_iff₀ (zero_lt_one.trans_le hJ)).mpr (by simpa only [a,mul_comm] using h.1))
    (ha'.atTop_div_const (zero_lt_one.trans_le hJ))
  have hnmem (n : ℕ) : ((q n).n:ℝ) ∈ Set.Icc (0:ℝ) (p n).upper :=
    ⟨Nat.cast_nonneg _,(Nat.floor_le (q n).nonneg).trans (q n).inside.2⟩
  have hgeoR := hGeo.mono fun n hn ↦ hn _ (hnmem n)
  have hW : Tendsto (fun n ↦ shiftedLoads (q n).rho 0) atTop atTop := by
    apply tendsto_atTop_mono' (f₁:=fun n ↦ (x n).k) atTop _ hk
    filter_upwards [hgeoR] with n hn
    rw [RoundedCount.rho,shiftedLoads_lift]
    exact hn.1
  have hS : Tendsto (fun n ↦ (q n).scale) atTop atTop := by
    apply tendsto_atTop_mono' (f₁:=fun n ↦ √((x n).k)) atTop _ (tendsto_sqrt_atTop.comp hk)
    filter_upwards [hgeoR] with n hn
    rw [sqrt_le_iff]
    refine ⟨(q n).scale_spec.pos.le,hn.1.trans ?_⟩
    rw [← shiftedLoads_lift]
    exact (q n).scale_spec.square 0
  have hN : Tendsto (fun n ↦ (q n).n) atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R:=ℝ)).mp
    apply tendsto_atTop.mpr
    intro K
    filter_upwards [(hS.const_mul_atTop hf).eventually_ge_atTop (K+1)] with n hn
    linarith only [hn,(q n).count_lower]
  have hrg : Regime (fun n ↦ (q n).sample) 1 := by
    refine ⟨?_,Eventually.of_forall fun n ↦ (q n).tilt.1,Eventually.of_forall fun n ↦ ?_⟩
    · exact hW.congr (fun n ↦ congrFun (q n).sample_w.symm 0)
    · intro i j hij
      have hh := (q n).regular.strict hij
      unfold RoundedCount.sample
      simpa only [shiftedLoads,RoundedCount.rho,RoundedCount.n,Nat.cast_add,Nat.cast_one,add_lt_add_iff_right,Nat.cast_lt] using hh
  have hNear := rounded_count_near q hN hrg
  have hWidth : Tendsto (fun n ↦ width (q n).z.v 0 * log (x n).a / ((x n).a:ℝ)) atTop (𝓝 0) := by
    have hp := (power_log_over_a_zero ha' (fun n ↦ (x n).a_pos) (by norm_num : (7/8:ℝ) < 1)).const_mul b
    rw [mul_zero] at hp
    apply squeeze_zero' _ _ hp
    · exact Eventually.of_forall fun n ↦ div_nonneg (mul_nonneg ((q n).z.width_pos 0).le (x n).log_a_pos.le) (x n).a_pos.le
    · filter_upwards [hgeoR] with n hn
      let y := q n
      have h₁ := (width_head_bounds y.z y.scale_spec y.regular.strict.antitone y.regular.lower y.tilt.1).2 0
      have h₂ : y.A ≤ (a n)^(7/8:ℝ) := by
        unfold RoundedCount.A RoundedCount.scale
        rw [RoundedCount.rho,shiftedLoads_lift]
        exact hn.2.2.2.2
      have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ hb.le)
      rw [← mul_div_assoc,← mul_assoc b]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₃ (x n).log_a_pos.le) (x n).a_pos.le
  have hNeg : ∀ᶠ n in atTop, (q n).u < 0 := Eventually.of_forall fun n ↦ (q n).tilt_neg
    (rpow_pos_of_pos (x n).log_a_pos _)
  have hSpreadA : Tendsto (fun n ↦ width (q n).z.v 0 * (-(q n).u)) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n ↦ countSpeed (a n)/(4*v)) _
      ((countSpeed_tendsto ha').atTop_div_const (mul_pos (by norm_num) hv))
    intro n
    let y := q n
    have hξ : 0 ≤ -y.u := neg_nonneg.mpr y.tilt.2
    have he := (width_head_bounds y.z y.scale_spec y.regular.strict.antitone y.regular.lower y.tilt.1).1
    have hU := (y.tilt_mul_width_scale (rpow_pos_of_pos (x n).log_a_pos _)).1
    apply (div_le_iff₀ (mul_pos (by norm_num) hv)).mpr
    have ht : y.A ≤ width y.z.v 0 * (2*v) := (div_le_iff₀ (mul_pos (by norm_num) hv)).mp he
    have hm := mul_le_mul_of_nonneg_left ht hξ
    change countSpeed (a n) ≤ width y.z.v 0 * (-y.u) * (4*v)
    linarith only [hm,hU]
  have hroom : ∀ᶠ n in atTop, 2*(1:ℝ)*width (q n).z.v 0 ≤ ((x n).a:ℝ) :=
    Saddle.eventually_headRoom (fun n ↦ (q n).z) ha
      (Saddle.headWidth_div_tendsto (fun n ↦ (q n).z) ha hWidth) _
  have hSpread := Saddle.countPole_mul_sqrt_variance_tendsto (fun n ↦ (q n).z)
    (by norm_num : (0:ℝ) < 1) hW ((Eventually.of_forall fun n ↦ (q n).tilt.1).and hNeg) hSpreadA hroom
  refine ⟨hrg,⟨fun _ ↦ hNeg,fun _ ↦ hSpread,fun _ ↦ hNear⟩,hWidth,?_⟩
  filter_upwards [hgeoR] with n hn
  rw [RoundedCount.sample_w,RoundedCount.rho,shiftedLoads_lift]
  exact hn.2.1.trans (by rw [← rpow_ofNat]; exact rpow_le_rpow_of_exponent_le (by
    exact_mod_cast Nat.one_le_of_lt (Nat.zero_lt_of_lt (x n).a_ge_two)) (by norm_num))

end
end Foulkes.FixedScale.ShiftSparse
