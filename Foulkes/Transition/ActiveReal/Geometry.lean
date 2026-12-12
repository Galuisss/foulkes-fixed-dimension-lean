import Foulkes.Transition.ActiveReal.Basic
import Foulkes.Transition.Scales

namespace Foulkes.FixedScale.Transition.ActiveReal

open Finset Filter Topology Real Spatial

noncomputable section

variable {r : ℕ}

theorem exp_sum_le {k d : ℕ} (S : Finset (Atom k d)) (u : ℝ) {v : Fin k → ℝ}
    (hv : ∀ i, v i < 0) :
    ∑ α ∈ S, exp (logAt α u v) ≤ exp u * volume v := by
  have hs := box_sum S (fun i j => exp (v i)^j) (fun _ _ => by positivity)
  simp only [logAt,exp_add,exp_sum,exp_nat_mul,← mul_sum]
  apply mul_le_mul_of_nonneg_left (hs.trans ?_) (exp_pos _).le
  unfold volume
  exact prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => by positivity)
    (fun i _ => by
      simpa only [width,Nat.zero_add,pow_one] using
        (geom_zero (exp_pos (v i)).le (exp_lt_one_iff.mpr (hv i)) 0 d))

theorem count_le_scaled_volume {d : ℕ} {w : Fin (r+2) → ℝ} {u : ℝ}
    (z : Saddle d w u) (hu : u < 0) :
    z.countMean ≤ (exp u * volume z.v)/(1-exp u) := by
  unfold Saddle.countMean mean
  have hdist := sub_pos.mpr (exp_lt_one_iff.mpr hu)
  calc
    _ ≤ ∑ α ∈ parts (r+2) d 2, exp (logAt α u z.v)/(1-exp u) :=
      sum_le_sum fun α _ => ?_
    _ ≤ _ := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (exp_sum_le _ _ z.neg) hdist.le
  apply div_le_div_of_nonneg_left (exp_pos _).le hdist
  apply sub_le_sub_left
  apply exp_le_exp.mpr
  unfold logAt
  have h := sum_nonpos (s:=univ) (fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) (part α i)) (z.neg i).le)
  linarith

/-- A fixed negative count tilt puts the counting mean below `a` throughout
the range where the spatial volume scale is bounded by `C*a`. -/
theorem exists_low_endpoint (r : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ M ≥ (1:ℝ), ∀ (q : Configuration r) (d : ℕ),
      q.scale ≤ C*q.a → 2^(r+3) < loads q 0 →
      ∀ z : Saddle d (loads q) (-M), z.countMean ≤ q.a := by
  let ε := 1/(2*(r+3:ℝ)*C)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨M,hM,hsmall⟩ := Saddle.exists_low_tilt r hε
  refine ⟨M+1,by linarith,?_⟩
  intro q d hq hw z
  obtain ⟨Q,hQ,_,hR⟩ := loads_scale q
  have hu : -(M+1) < 0 := by linarith
  have hex : exp (-(M+1)) ≤ 1/2 := by
    have he := add_one_le_exp (M+1)
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num : (0:ℝ)<1/2)]
    norm_num
    linarith
  have hvol := z.scaled_volume hw hQ hε
    ((mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith : -(M+1) ≤ -M))
      (by have := Saddle.lowerConstant_pos r 0; positivity)).trans hsmall)
  have hQ' : Q ≤ (r+3:ℝ)*C*q.a := by
    exact hR.trans ((mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (r+3:ℝ))).trans_eq
      (by ring))
  refine (count_le_scaled_volume z hu).trans ?_
  rw [div_le_iff₀ (sub_pos.mpr (exp_lt_one_iff.mpr hu))]
  have hqt : ε*Q ≤ (q.a:ℝ)/2 := (mul_le_mul_of_nonneg_left hQ' hε.le).trans_eq (by
    dsimp [ε]
    have hp : (r+3:ℝ) ≠ 0 := by positivity
    field_simp [hC.ne',hp])
  linarith only [hvol,hqt,mul_le_mul_of_nonneg_left hex q.a_pos.le]

theorem volume_bounds (q : Configuration r) {d : ℕ} {u M : ℝ}
    (z : Saddle d (loads q) u) (hw : 2^(r+3) < loads q 0) (hm : -M ≤ u) :
    q.scale ≤ 2^(r+2)*volume z.v ∧
      volume z.v ≤ (Saddle.volumeConstant r M*(r+3))*q.scale := by
  obtain ⟨Q,hQ,hQ₀,hQ₁⟩ := loads_scale q
  exact ⟨hQ₀.trans (z.scale_le hQ), (z.volume_le hQ hw hm).trans
    ((mul_le_mul_of_nonneg_left hQ₁ (by
      have := Saddle.lowerConstant_pos r M
      unfold Saddle.volumeConstant
      positivity)).trans_eq (by ring))⟩

theorem width_sub_one_le (q : Configuration r) {d : ℕ} {u M : ℝ}
    (z : Saddle d (loads q) u) (hw : 2^(r+3) < loads q 0) (hm : -M ≤ u)
    (i : Fin (r+2)) :
    width z.v i-1 ≤ 2^(r+2)*Saddle.lowerConstant r M * (loads q i/q.scale) := by
  have hv := (volume_bounds q z hw hm).1
  rw [← mul_div_assoc,le_div_iff₀ q.scale_pos]
  exact (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr (width_ge z.neg i))).trans
    (by
      have h := mul_le_mul_of_nonneg_left (z.lower hw hm i)
        (show (0:ℝ) ≤ 2^(r+2) by positivity)
      linarith only [h])

theorem saddle_geometry (r : ℕ) (M : ℝ) {K : ℝ} (hK : 0 < K) :
    ∃ C > (0:ℝ), ∀ (q : Configuration r) {d : ℕ} {u : ℝ}
      (z : Saddle d (loads q) u), q.Normal → q.scale ≤ K*q.k →
      2^(r+3) < loads q 0 → -M ≤ u →
      q.scale ≤ C*volume z.v ∧ volume z.v ≤ C*q.scale ∧
      q.aScale ≤ C*(width z.v 0-1) ∧ width z.v 0 ≤ C*q.aScale ∧
      (∀ i ≠ 0, width z.v i ≤ C*colorScale q) ∧ 1/C ≤ exp (z.v 1) := by
  let V := Saddle.volumeConstant r M*(r+3)
  let D := 2^(r+2)*Saddle.lowerConstant r M
  let C := 2^(r+2)+2*V+(1+D*(r+3))+(2*V*K+1)
  have hV : 0 < V := by
    have := Saddle.lowerConstant_pos r M
    unfold V Saddle.volumeConstant
    positivity
  have hD : 0 < D := by unfold D; exact mul_pos (by positivity) (Saddle.lowerConstant_pos r M)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro q d u z hn hk hw hm
  have hv := volume_bounds q z hw hm
  have hm' := q.normal_m_pos hn
  have hA : 1 ≤ q.aScale := (configuration_scale q).head_ratio_ge_one
    (fun i j h => by
      change (q.rows j.succ:ℝ) ≤ q.rows i.succ
      exact_mod_cast q.sorted (Fin.succ_le_succ_iff.mpr h))
    (by
      change (1:ℝ) ≤ q.m
      have ha : (2:ℝ) ≤ q.a := by exact_mod_cast q.a_ge_two
      linarith only [ha,hn.1])
  have hB := one_le_colorScale hn
  have hhead : q.aScale ≤ (2*V)*(width z.v 0-1) := by
    unfold Configuration.aScale
    rw [div_le_iff₀ q.scale_pos]
    exact ((loads_bounds q 0).1.trans (z.upper 0)).trans
      (by
        have h := mul_le_mul_of_nonneg_left hv.2
          (show 0 ≤ 2*(width z.v 0-1) by linarith only [width_ge z.neg 0])
        linarith only [h])
  have hW₀ : loads q 0/q.scale ≤ (r+3)*q.aScale := by
    rw [loads_head,Configuration.aScale,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ q.scale_pos.le
    have ha : (2:ℝ) ≤ q.a := by exact_mod_cast q.a_ge_two
    have h := mul_nonneg (show (0:ℝ) ≤ r+2 by positivity)
      (show 0 ≤ q.m-1 by linarith only [ha,hn.1])
    nlinarith only [h]
  have hW (i : Fin (r+2)) (hi : i ≠ 0) : loads q i/q.scale ≤ (r+3)*colorScale q := by
    have hi' : (1 : Fin (r+2)) ≤ i := by
      have h : i.val ≠ 0 := fun he => hi (Fin.ext he)
      change 1 ≤ i.val
      omega
    have hrow : (q.rows i.succ:ℝ) ≤ q.k := by
      change (q.rows i.succ:ℝ) ≤ q.rows (1 : Fin (r+2)).succ
      exact_mod_cast q.sorted (Fin.succ_le_succ_iff.mpr hi')
    have hdiv : q.k/q.scale ≤ colorScale q :=
      (div_le_iff₀ q.scale_pos).mpr (mul_comm q.scale (colorScale q) ▸ k_le_scale_mul_colorScale hn)
    calc
      _ ≤ (q.k+(r+2))/q.scale :=
        div_le_div_of_nonneg_right ((loads_bounds q i).2.trans (add_le_add_left hrow _)) q.scale_pos.le
      _ ≤ colorScale q+(r+2) := by
        rw [add_div]
        exact add_le_add hdiv (div_le_self (by positivity) q.one_le_scale)
      _ ≤ _ := by
        have h := mul_nonneg (show (0:ℝ) ≤ r+2 by positivity) (sub_nonneg.mpr hB)
        nlinarith only [h]
  have hp : 0 ≤ D*(r+3) := mul_nonneg hD.le (by positivity)
  have hVK : 0 ≤ 2*V*K := mul_nonneg (by positivity) hK.le
  have htwo : (0:ℝ) ≤ 2^(r+2) := by positivity
  have hc₁ : 2^(r+2) ≤ C := by unfold C; linarith only [hV,hp,hVK]
  have hc₂ : 2*V ≤ C := by unfold C; linarith only [htwo,hp,hVK]
  have hc₃ : 1+D*(r+3) ≤ C := by unfold C; linarith only [htwo,hV,hVK]
  have hc₄ : 2*V*K+1 ≤ C := by unfold C; linarith only [htwo,hV,hp]
  refine ⟨hv.1.trans (mul_le_mul_of_nonneg_right hc₁ z.volume_pos.le),
    hv.2.trans (mul_le_mul_of_nonneg_right (show V ≤ C by linarith) q.scale_pos.le),
    hhead.trans (mul_le_mul_of_nonneg_right hc₂ (sub_nonneg.mpr (width_ge z.neg 0))),?_,?_,?_⟩
  · have h := (width_sub_one_le q z hw hm 0).trans (mul_le_mul_of_nonneg_left hW₀ hD.le)
    have hh := mul_le_mul_of_nonneg_right hc₃ (zero_le_one.trans hA)
    change (1+D*(r+3))*q.aScale ≤ C*q.aScale at hh
    change width z.v 0-1 ≤ D*((r+3)*q.aScale) at h
    linarith only [h,hh,hA]
  · intro i hi
    have h := (width_sub_one_le q z hw hm i).trans (mul_le_mul_of_nonneg_left (hW i hi) hD.le)
    have hh := mul_le_mul_of_nonneg_right hc₃ (zero_le_one.trans hB)
    change (1+D*(r+3))*colorScale q ≤ C*colorScale q at hh
    change width z.v i-1 ≤ D*((r+3)*colorScale q) at h
    linarith only [h,hh,hB]
  · have hR : (1/K)*q.scale ≤ q.k := by
      rw [one_div,inv_mul_eq_div,div_le_iff₀ hK,mul_comm]
      exact hk
    have hf : (1 : Fin (r+2)) = (0 : Fin (r+1)).succ := Fin.ext rfl
    have h := reference_firstColorRadius_ge q z.v z.neg hV (one_div_pos.mpr hK) hv.2 hR
      (hf ▸ (loads_bounds q 1).1.trans (z.upper 1))
    rw [hf]
    refine le_trans (one_div_le_one_div_of_le (by positivity) hc₄) ?_
    convert h using 1
    field_simp [hK.ne']


end
end Foulkes.FixedScale.Transition.ActiveReal
