import Foulkes.FixedScale.ShiftSparse.RowPlan

namespace Foulkes.FixedScale.ShiftSparse

open Finset Filter Topology Real Parts Spatial

noncomputable section

private theorem real_power_div {a b : ℝ} (ha : 0 < a) : a^b/a = 1/a^(1-b) := by
  nth_rw 2 [← rpow_one a]
  rw [← rpow_sub ha,one_div,← rpow_neg ha.le]
  congr 1
  ring

theorem power_log_over_a_zero {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) (hpos : ∀ n, 0 < a n)
    {b : ℝ} (hb : b < 1) : Tendsto (fun n ↦ (a n)^b*log (a n)/a n) atTop (𝓝 0) := by
  refine (log_div_power_zero ha (sub_pos.mpr hb)).congr fun n ↦ ?_
  rw [mul_comm, mul_div_assoc,real_power_div (hpos n),mul_one_div]

theorem log_double_le {a : ℝ} (ha : 1 ≤ a) (hl : 1 ≤ log a) :
    log (2*(a+1)) ≤ (1+log 4)*log a := by
  have hp : 0 < a := zero_lt_one.trans_le ha
  have he := log_le_log (show 0 < 2*(a+1) by positivity) (show 2*(a+1) ≤ 4*a by linarith only [ha])
  rw [log_mul (by norm_num : (4:ℝ) ≠ 0) hp.ne'] at he
  linarith only [he,mul_le_mul_of_nonneg_left hl (log_nonneg (by norm_num : (1:ℝ) ≤ 4))]

theorem eventual_comparable_geometry {r : ℕ} (x : ℕ → Configuration r) (j : ℕ → ℕ)
    (p : ∀ n, RowPlan (x n) (j n)) (ha : Tendsto (fun n ↦ (x n).a) atTop atTop)
    (hR : Tendsto (fun n ↦ (x n).scale/((x n).a:ℝ)) atTop (𝓝 0))
    (hRows : ∃ J D : ℝ, 1 ≤ J ∧ 1 ≤ D ∧
      ∀ᶠ n in atTop, ((x n).a:ℝ) ≤ J*(x n).k ∧ (x n).m+(r+2:ℝ) ≤ D*(x n).k) :
    ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) (p n).upper,
      let w := lift (shiftedLoads (p n).σ) (p n).i t
      let R := liftScale (shiftedLoads (p n).σ) (p n).i t
      let A := w 0/R
      (x n).k ≤ w 0 ∧ w 0 ≤ ((x n).a:ℝ)^(7/4:ℝ) ∧ R ≤ (r+3:ℝ)*(x n).scale ∧
      ((x n).a:ℝ)^(headExponent r) ≤ A ∧ A ≤ ((x n).a:ℝ)^(7/8:ℝ) := by
  obtain ⟨J,D,hJ,hD,hRows⟩ := hRows
  have ha' := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  have hq := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp ha'
  filter_upwards [ha'.eventually_ge_atTop (J^2),hq.eventually_ge_atTop D,hRows,
    hR.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hJ₂ hD₂ hn hR₁
  intro t ht
  let a : ℝ := (x n).a
  let q := p n
  let w := lift (shiftedLoads q.σ) q.i t
  let R := liftScale (shiftedLoads q.σ) q.i t
  let A := w 0/R
  have hgeo := row_lift_geometry (x n) q.strip q.i ht.1 (ht.2.trans (min_le_right _ _))
  have hR₂ : (x n).scale ≤ a := by simpa only [one_mul] using (div_le_iff₀ (x n).a_pos).mp hR₁.le
  have hCube : (x n).k^2 ≤ a^3 := (configuration_third_sq_le_scale_cube (x n)).trans
    (pow_le_pow_left₀ (x n).scale_pos.le hR₂ 3)
  have hk := rpow_quarter_lt_of_cube (x n).a_pos (show 0 ≤ (x n).k by exact Nat.cast_nonneg _) hCube
  have hW := hgeo.2.1.trans (hn.2.trans (mul_le_mul_of_nonneg_left hk (zero_le_one.trans hD)))
  have hRpos : 0 < R := (liftScale_spec_of_nonneg (shiftedLoads_pos q.σ) q.i ht.1).pos
  have hA : 0 ≤ A := div_nonneg ((show 0 ≤ (x n).k by exact Nat.cast_nonneg _).trans hgeo.1) hRpos.le
  have hP := head_ratio_power_bounds (r:=r) (x n).a_pos (zero_lt_one.trans_le hJ) hA hJ₂ hD₂
    (hn.1.trans (mul_le_mul_of_nonneg_left hgeo.1 (zero_le_one.trans hJ))) hW hgeo.2.2.2.1 hgeo.2.2.2.2
  change D ≤ ((x n).a:ℝ)^(1/4:ℝ) at hD₂
  have hW' : w 0 ≤ a^(7/4:ℝ) := hW.trans ((mul_le_mul_of_nonneg_right hD₂ (rpow_nonneg (x n).a_pos.le _)).trans_eq (by
    rw [← rpow_add (x n).a_pos]
    norm_num
    rfl))
  exact ⟨hgeo.1,hW',hgeo.2.2.1,hP.1,hP.2⟩

/-- All the hypotheses of the adaptive mean crossing hold eventually in
the comparable-row regime. -/
theorem eventually_pick {r : ℕ} (x : ℕ → Configuration r) (j : ℕ → ℕ)
    (p : ∀ n, RowPlan (x n) (j n)) (ha : Tendsto (fun n ↦ (x n).a) atTop atTop)
    (hR : Tendsto (fun n ↦ (x n).scale/((x n).a:ℝ)) atTop (𝓝 0))
    (hj : ∀ᶠ n in atTop, (x n).a ≤ j n)
    (hRows : ∃ J D : ℝ, 1 ≤ J ∧ 1 ≤ D ∧
      ∀ᶠ n in atTop, ((x n).a:ℝ) ≤ J*(x n).k ∧ (x n).m+(r+2:ℝ) ≤ D*(x n).k) :
    ∀ᶠ n in atTop, Nonempty ((p n).Pick 1) := by
  have hgeo := eventual_comparable_geometry x j p ha hR hRows
  obtain ⟨J,D,hJ,hD,hrows⟩ := hRows
  let a (n : ℕ) : ℝ := (x n).a
  let c := 4*(J+(r+2:ℝ))
  let C := (r+2:ℝ)*(1+Saddle.lowerConstant r 1*2^(r+2))*(1+log 4)
  let F := 2^(r+2)*Saddle.volumeConstant r 1*(r+3:ℝ)*2
  have hc : 0 < c := by unfold c; linarith only [hJ,Nat.cast_nonneg (α:=ℝ) r]
  have hC : 0 < C := by
    have := Saddle.lowerConstant_pos r 1
    have := log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
    unfold C
    positivity
  have hF : 0 < F := by unfold F; have := Saddle.volumeConstant_pos r 1; positivity
  have ha' := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  have hLog := tendsto_log_atTop.comp ha'
  have hk : Tendsto (fun n ↦ (x n).k) atTop atTop := tendsto_atTop_mono' (f₁:=fun n ↦ a n/J) atTop
    (hrows.mono fun n h ↦ (div_le_iff₀ (zero_lt_one.trans_le hJ)).mpr (by simpa only [a,mul_comm] using h.1))
    (ha'.atTop_div_const (zero_lt_one.trans_le hJ))
  have hq := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp ha'
  have hp := power_log_over_a_zero ha' (fun n ↦ (x n).a_pos) (by norm_num : (7/8:ℝ) < 1)
  have htilt := log_power_div_power_zero ha' (p:=1/4) (headExponent_pos r)
  filter_upwards [hgeo,hrows,hj,ha'.eventually_ge_atTop c,ha'.eventually_ge_atTop (2*buffer r),
    hk.eventually_gt_atTop (2^(r+3)),hq.eventually_gt_atTop (D/(endpointConstant r 1)),
    hLog.eventually_ge_atTop 1,htilt.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    hp.eventually (gt_mem_nhds (show 0 < 1/(2*c*C) by positivity)),
    hR.eventually (gt_mem_nhds (show 0 < 1/(2*c*F) by positivity)),
    hR.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hgeom hrow hj' hac hab hkn hq' hlog ht hp' hR' hR₁
  let q := p n
  have aPos : 0 < a n := (x n).a_pos
  have aOne : 1 ≤ a n := by change (1:ℝ) ≤ (x n).a; exact_mod_cast (show 1 ≤ (x n).a from (by have := (x n).a_ge_two; omega))
  have hupper := q.room_of_slack hj' hJ hrow.1 hac
  have hmax : q.upper ∈ Set.Icc (0:ℝ) q.upper := ⟨q.upper_nonneg,le_rfl⟩
  have hcap₀ : (x n).m+(r+2:ℝ) < endpointConstant r 1*(a n)^2 := by
    have hRa : (x n).scale ≤ a n := by simpa only [one_mul] using (div_le_iff₀ aPos).mp hR₁.le
    have hk₀ : 0 ≤ (x n).k := Nat.cast_nonneg _
    have hkK := rpow_quarter_lt_of_cube aPos hk₀ ((configuration_third_sq_le_scale_cube (x n)).trans
      (pow_le_pow_left₀ (x n).scale_pos.le hRa 3))
    refine (hrow.2.trans (mul_le_mul_of_nonneg_left hkK (zero_le_one.trans hD))).trans_lt ?_
    change D/endpointConstant r 1 < (a n)^(1/4:ℝ) at hq'
    have he := (div_lt_iff₀ (endpoint_pos r 1)).mp hq'
    have hh := mul_lt_mul_of_pos_right he (rpow_pos_of_pos aPos (3/2:ℝ))
    have hh' : D*(a n)^(3/2:ℝ) < endpointConstant r 1*(a n)^(7/4:ℝ) := by
      rw [mul_comm ((a n)^(1/4:ℝ)),mul_assoc,← rpow_add aPos] at hh
      norm_num at hh
      exact hh
    refine hh'.trans_le (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le aOne (by norm_num : (7/4:ℝ) ≤ 2))
      (endpoint_pos r 1).le |>.trans_eq (by rw [rpow_ofNat]))
  apply q.pick_exists (M:=1)
  · exact fun t ht ↦ q.lower hkn ht hab hcap₀
  · intro t htm
    have hA := (hgeom t htm).2.2.2.1
    have hApos := (rpow_pos_of_pos aPos (headExponent r)).trans_le hA
    have hL : 0 < countSpeed (a n) := rpow_pos_of_pos ((x n).log_a_pos) _
    have hhh := div_le_div_of_nonneg_left hL.le (rpow_pos_of_pos aPos _) hA
    rw [adaptiveTilt_eq _ _ htm.1,neg_div]
    exact ⟨neg_le_neg (hhh.trans ht.le),neg_nonpos.mpr (div_nonneg hL.le hApos.le)⟩
  · let T := liftScale (shiftedLoads q.σ) q.i q.upper
    let A := lift (shiftedLoads q.σ) q.i q.upper 0/T
    have hA := (hgeom q.upper hmax).2.2.2.2
    have hT := (hgeom q.upper hmax).2.2.1
    have hlog₁ := log_double_le aOne hlog
    have hlog₀ : 0 ≤ log (2*(a n+1)) := log_nonneg (by linarith only [aOne])
    have hm₀ := rpow_le_rpow_of_exponent_le aOne (by norm_num : (0:ℝ) ≤ 7/8)
    rw [rpow_zero] at hm₀
    have hC₀ : 0 ≤ Saddle.lowerConstant r 1*2^(r+2) := by have := Saddle.lowerConstant_pos r 1; positivity
    have hA₁ : 1+Saddle.lowerConstant r 1*2^(r+2)*A ≤
        (1+Saddle.lowerConstant r 1*2^(r+2))*(a n)^(7/8:ℝ) := by
      linarith only [hm₀,mul_le_mul_of_nonneg_left hA hC₀]
    have hlog₂ : (r+2:ℝ)*(1+Saddle.lowerConstant r 1*2^(r+2)*A)*log (2*(a n+1)) ≤
        C*((a n)^(7/8:ℝ)*log (a n)) := by
      have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hA₁ (show 0 ≤ (r+2:ℝ) by positivity)) hlog₁
        hlog₀ (show 0 ≤ (r+2:ℝ)*((1+Saddle.lowerConstant r 1*2^(r+2))*(a n)^(7/8:ℝ)) by positivity)
      unfold C
      exact h₁.trans_eq (by ring)
    have hT' : 2^(r+2)*Saddle.volumeConstant r 1*T*2 ≤ F*(x n).scale := by
      have h₁ := mul_le_mul_of_nonneg_left hT (show 0 ≤ (2:ℝ)^(r+2)*Saddle.volumeConstant r 1 by
        have := Saddle.volumeConstant_pos r 1; positivity)
      unfold F
      linarith only [h₁]
    have hS₁ : (a n)^(7/8:ℝ)*log (a n) ≤ 1/(2*c*C)*a n := (div_le_iff₀ aPos).mp hp'.le
    have hS₂ := (div_le_iff₀ aPos).mp hR'.le
    have hP₁ : C*((a n)^(7/8:ℝ)*log (a n)) ≤ a n/(2*c) := by
      have hh := mul_le_mul_of_nonneg_left hS₁ hC.le
      exact hh.trans_eq (by field_simp [hc.ne',hC.ne'])
    have hP₂ : F*(x n).scale ≤ a n/(2*c) := by
      have hh := mul_le_mul_of_nonneg_left hS₂ hF.le
      exact hh.trans_eq (by field_simp [hc.ne',hF.ne'])
    have hsum := add_le_add (hlog₂.trans hP₁) (hT'.trans hP₂)
    simp only [mul_div_assoc]
    refine hsum.trans ?_
    rw [show a n/(2*c)+a n/(2*c) = a n/c by ring]
    exact hupper

end
end Foulkes.FixedScale.ShiftSparse
