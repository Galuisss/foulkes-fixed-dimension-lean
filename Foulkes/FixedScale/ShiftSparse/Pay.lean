import Foulkes.FixedScale.ShiftSparse.PickGeometry
import Foulkes.FixedScale.ShiftSparse.Loss

namespace Foulkes.FixedScale.ShiftSparse

open Finset Filter Topology Real Parts Spatial

noncomputable section

private theorem mixed_tilt_limit {a A ξ : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (ha₀ : ∀ n, 0 < a n) (ha₁ : ∀ n, 0 < log (a n)) {e : ℝ} (he : 0 < e)
    (hA : ∀ᶠ n in atTop, (a n)^e ≤ A n) (hξ : ∀ n, 0 ≤ ξ n)
    (hG : ∀ n, ξ n*A n ≤ 2*countSpeed (a n)) :
    Tendsto (fun n ↦ ξ n^(3/2:ℝ)*A n) atTop (𝓝 0) := by
  have hP := (log_power_div_power_zero ha (p:=3/8) (h:=e/2) (by positivity)).const_mul ((2:ℝ)^(3/2:ℝ))
  rw [mul_zero] at hP
  apply squeeze_zero' _ _ hP
  · filter_upwards [hA] with n hn
    exact mul_nonneg (rpow_nonneg (hξ n) _) ((rpow_nonneg (ha₀ n).le _).trans hn)
  · filter_upwards [hA] with n hn
    have hA₀ := (rpow_pos_of_pos (ha₀ n) e).trans_le hn
    have hξ' := (le_div_iff₀ hA₀).mpr (hG n)
    have hL : 0 ≤ countSpeed (a n) := rpow_nonneg (ha₁ n).le _
    calc
      _ ≤ (2*countSpeed (a n)/A n)^(3/2:ℝ)*A n :=
        mul_le_mul_of_nonneg_right (rpow_le_rpow (hξ n) hξ' (by norm_num)) hA₀.le
      _ = (2:ℝ)^(3/2:ℝ)*((log (a n))^(3/8:ℝ)/(A n)^(1/2:ℝ)) := by
        rw [div_rpow (by positivity) hA₀.le,mul_rpow (by norm_num : (0:ℝ) ≤ 2) hL]
        unfold countSpeed
        rw [← rpow_mul (ha₁ n).le]
        have he : ((1/4:ℝ)*(3/2)) = 3/8 := by norm_num
        rw [he]
        have hAp : (A n)/(A n)^(3/2:ℝ) = 1/(A n)^(1/2:ℝ) := by
          nth_rw 1 [← rpow_one (A n)]
          rw [← rpow_sub hA₀,one_div,← rpow_neg hA₀.le]
          norm_num
        calc
          _ = (2:ℝ)^(3/2:ℝ)*(log (a n))^(3/8:ℝ)*((A n)/(A n)^(3/2:ℝ)) := by ring
          _ = _ := by rw [hAp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (rpow_nonneg (ha₁ n).le _) (rpow_pos_of_pos (ha₀ n) _)
          (by rw [show e/2 = e*(1/2) by ring,rpow_mul (ha₀ n).le]; exact
            rpow_le_rpow (rpow_nonneg (ha₀ n).le e) hn (by norm_num : (0:ℝ) ≤ 1/2))) (by positivity)

variable {r : ℕ} {x : ℕ → Configuration r} {j : ℕ → ℕ}

/-- The mean-centered count estimate and the oversized normalization
are paid by the selected horizontal row gain. -/
theorem picked_losses_paid (p : ∀ n, RowPlan (x n) (j n)) (q : ∀ n, (p n).Pick 1)
    (ha : Tendsto (fun n ↦ (x n).a) atTop atTop)
    (hR : Tendsto (fun n ↦ (x n).scale/((x n).a:ℝ)) atTop (𝓝 0))
    (hx : ∀ᶠ n in atTop, (x n).Legal)
    (hRows : ∃ J D : ℝ, 1 ≤ J ∧ 1 ≤ D ∧
      ∀ᶠ n in atTop, ((x n).a:ℝ) ≤ J*(x n).k ∧ (x n).m+(r+2:ℝ) ≤ D*(x n).k)
    (C g : ℝ) (hg : 0 < g) :
    ∀ᶠ n in atTop, exp ((x n).a*(q n).z.v 0) ≤ 1/2 ∧
      layerCost (d:=(x n).a) (x n) (q n).z.v (-(q n).u) (q n).n C + shellLoss (x n) (j n) (q n).z.v ≤
        g*max (q n).A ((q n).scale/(q n).A) := by
  unfold RowPlan.Pick at q
  let a (n : ℕ) : ℝ := (x n).a
  let A (n : ℕ) := (q n).A
  let R (n : ℕ) := (q n).scale
  let ξ (n : ℕ) := -(q n).u
  let b := 1+Saddle.lowerConstant r 1*(2:ℝ)^(r+2)
  let v := Saddle.volumeConstant r 1
  let K := log ((2:ℝ)^(r+3)*(r+2).factorial)+2*(r+3:ℝ)+1
  let B := 16*(r+2:ℝ)*b+1+|C|+K
  let F := 2*(2:ℝ)^(r+2)*tiltMixedConstant*v
  let H := log ((2:ℝ)^(r+3))+2*(r+2:ℝ)+1
  have hb : 0 < b := by unfold b; have := Saddle.lowerConstant_pos r 1; positivity
  have hv : 0 < v := Saddle.volumeConstant_pos r 1
  have hK : 0 < K := by
    have h := log_nonneg (show 1 ≤ (2:ℝ)^(r+3)*(r+2).factorial from
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by exact_mod_cast Nat.factorial_pos _))
    unfold K
    positivity
  have hB : 0 < B := by unfold B; positivity
  have hF : 0 ≤ F := by unfold F; have := tiltMixedConstant_nonneg; positivity
  have ha' : Tendsto a atTop atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  have hLog := tendsto_log_atTop.comp ha'
  have hGeom := (eventual_comparable_geometry x j p ha hR hRows).mono fun n hh ↦ (p n).pick_geometry (q n) hh
  obtain ⟨hr,hwin,hwidth,-⟩ := picked_window p q ha hR hRows
  have hN := hwin.near rfl
  have hwidth' := hwidth.const_mul H
  rw [mul_zero] at hwidth'
  have hNorm := (log_div_power_zero ha' (headExponent_pos r)).const_mul B
  rw [mul_zero] at hNorm
  have hξ (n) : 0 ≤ ξ n := neg_nonneg.mpr (q n).tilt.2
  have hξA (n) : ξ n*A n ≤ 2*countSpeed (a n) :=
    ((q n).tilt_mul_width_scale (rpow_pos_of_pos (x n).log_a_pos _)).2
  have hMix := (mixed_tilt_limit ha' (fun n ↦ (x n).a_pos) (fun n ↦ (x n).log_a_pos)
    (headExponent_pos r) (hGeom.mono fun n h ↦ h.2.2.2.1) hξ hξA).const_mul F
  rw [mul_zero] at hMix
  filter_upwards [hGeom,hx,hLog.eventually_ge_atTop 1,hwidth'.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    hNorm.eventually (gt_mem_nhds (show 0 < g/2 by positivity)),
    hMix.eventually (gt_mem_nhds (show 0 < g/2 by positivity)),hN.eventually (Metric.ball_mem_nhds _ zero_lt_one)]
    with n hgeo hx' hlog hWidth hnorm hmix hnear
  let y := q n
  have ha₀ := (x n).a_pos
  have hA₀ := y.A_pos
  have hw : H*width y.z.v 0*log (a n)/a n ≤ 1 := by
    simpa only [mul_div_assoc,mul_assoc] using hWidth.le
  have hh := (div_le_iff₀ ha₀).mp hw
  obtain ⟨hhalf,hCut⟩ := shell_cutoff_small (x n) hx' y.z.neg hlog (by simpa only [one_mul,← mul_assoc] using hh)
  have hShell := shellLoss_le (x n) (j n) hx' y.z.v hlog hCut
  have hnear' : |y.z.countMean-y.n| ≤ √y.z.variance := by
    change dist ((y.z.countMean-(y.n:ℝ))/√y.z.variance) 0 < 1 at hnear
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (sqrt_nonneg _),div_lt_iff₀ (sqrt_pos.mpr y.z.variance_pos),one_mul] at hnear
    exact hnear.le
  have hu : -(ξ n) = y.u := neg_neg _
  let z : Saddle (x n).a (shiftedLoads y.rho) (-(ξ n)) :=
    ⟨y.z.v,by rw [hu]; exact y.z.count,y.z.neg,y.z.strict,y.z.fits,fun i ↦ by rw [hu]; exact y.z.eqs i⟩
  have hz : z.countMean = y.z.countMean := by
    change mean (parts (r+2) (x n).a 2) (-(ξ n)) y.z.v = mean (parts (r+2) (x n).a 2) y.u y.z.v
    rw [hu]
  have hzV : z.variance = y.z.variance := by
    change (∑ a ∈ parts (r+2) (x n).a 2, binaryCurvature (logAt a (-(ξ n)) y.z.v)) =
      ∑ a ∈ parts (r+2) (x n).a 2, binaryCurvature (logAt a y.u y.z.v)
    rw [hu]
  have hLayer := layerCost_le (x n) (ξ n) y.n C z (hξ n) (by rwa [hz,hzV])
  have hW : ∑ i, width y.z.v i ≤ (r+2:ℝ)*b*A n := by
    have he := (width_head_bounds y.z y.scale_spec y.regular.strict.antitone y.regular.lower y.tilt.1).2
    refine (sum_le_sum (s:=univ) (fun i _ ↦ he i)).trans_eq ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
    change (r+2:ℝ)*(b*A n) = _
    ring
  have hL : countSpeed (a n) ≤ log (a n) := by
    unfold countSpeed
    change 1 ≤ log (a n) at hlog
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hlog (by norm_num : (1/4:ℝ) ≤ 1)
  have hAxis : 8*ξ n*(∑ i, width y.z.v i) ≤ 16*(r+2:ℝ)*b*log (a n) := by
    exact (mul_le_mul_of_nonneg_left hW (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (hξ n))).trans (by
      have hh := mul_le_mul_of_nonneg_left ((hξA n).trans (mul_le_mul_of_nonneg_left hL (by norm_num)))
        (show 0 ≤ 8*(r+2:ℝ)*b by positivity)
      linarith only [hh])
  have hVol := y.z.volume_le y.scale_spec y.regular.lower y.tilt.1
  have hMixed : 2*(2:ℝ)^(r+2)*tiltMixedConstant*(ξ n)^(3/2:ℝ)*volume y.z.v ≤
      (g/2)*(R n/A n) := by
    have ht := mul_le_mul_of_nonneg_left hVol (show 0 ≤ 2*(2:ℝ)^(r+2)*tiltMixedConstant*(ξ n)^(3/2:ℝ) by
      have := tiltMixedConstant_nonneg
      have := hξ n
      positivity)
    refine ht.trans ?_
    have he := mul_le_mul_of_nonneg_right hmix.le (div_nonneg y.scale_spec.pos.le hA₀.le)
    have heq : F*(ξ n^(3/2:ℝ)*A n)*(R n/A n) = 2*(2:ℝ)^(r+2)*tiltMixedConstant*
        ξ n^(3/2:ℝ)*(Saddle.volumeConstant r 1*R n) := by
      unfold F v
      field_simp [show A n ≠ 0 from hA₀.ne']
    exact heq ▸ he
  have hNotMixed : B*log (a n) ≤ (g/2)*A n := by
    have hh := (div_le_iff₀ (rpow_pos_of_pos ha₀ (headExponent r))).mp
      (show B*log (a n)/(a n)^(headExponent r) ≤ g/2 by simpa only [mul_div_assoc] using hnorm.le)
    exact hh.trans (mul_le_mul_of_nonneg_left hgeo.2.2.2.1 (by positivity))
  refine ⟨hhalf,?_⟩
  change 1 ≤ log (a n) at hlog
  have hC' : C*log (a n) ≤ |C| * log (a n) := mul_le_mul_of_nonneg_right (le_abs_self C) ((x n).log_a_pos.le)
  have hLayer' : layerCost (d:=(x n).a) (x n) y.z.v (ξ n) y.n C + shellLoss (x n) (j n) y.z.v ≤
      B*log (a n)+(g/2)*(R n/A n) := by
    change layerCost (d:=(x n).a) (x n) y.z.v (ξ n) y.n C ≤ 8*ξ n*(∑ i, width y.z.v i)+
      2*(2:ℝ)^(r+2)*tiltMixedConstant*(ξ n)^(3/2:ℝ)*volume y.z.v+1+C*log (a n) at hLayer
    change shellLoss (x n) (j n) y.z.v ≤ K*log (a n) at hShell
    unfold B
    nlinarith only [hLayer,hShell,hAxis,hMixed,hC',hlog]
  refine hLayer'.trans ((add_le_add hNotMixed le_rfl).trans ?_)
  have h₁ := mul_le_mul_of_nonneg_left (le_max_left (A n) (R n/A n)) (show 0 ≤ g/2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right (A n) (R n/A n)) (show 0 ≤ g/2 by positivity)
  nlinarith only [h₁,h₂]

end
end Foulkes.FixedScale.ShiftSparse
