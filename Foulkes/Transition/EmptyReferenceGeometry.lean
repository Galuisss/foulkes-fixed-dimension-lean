import Foulkes.Transition.ActiveReal.Classification
import Foulkes.Transition.ActiveReal.Geometry

namespace Foulkes.FixedScale.Transition

open Real Filter Topology Spatial
noncomputable section

/-- The logarithmic horizon, positive-color pole and volume bounds for
any non-singleton reference in the transition range. -/
theorem eventually_emptyReference_geometry {r : ℕ} (q : CaseSequence r)
    (ha : Tendsto (fun n => (q n).a) atTop atTop) (hn : ∀ n, (q n).Normal)
    (hm : Tendsto (fun n => (q n).m/((q n).a:ℝ)^2) atTop (𝓝 0))
    (hk : UpperBound (fun n => (q n).scale) (fun n => (q n).k))
    (hR : UpperBound (fun n => (q n).scale) (fun n => (q n).a))
    (hH : UpperBound (fun n => (q n).hScale) (fun n => log (q n).a))
    (hH' : UpperBound (fun n => log (q n).a) (fun n => (q n).hScale)) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ n in atTop, ∀ z : ActiveReal.Reference (q n),
      2^(r+3) < ActiveReal.loads (q n) 0 ∧ -1/2 ≤ z.v 0 ∧
      D*log (q n).a ≤ -z.v 0*((q n).a:ℝ) ∧
      width z.v (Fin.succ 0) ≤ C*log (q n).a ∧
      ((q n).a:ℝ)^(1/2:ℝ) ≤ C*volume z.v ∧ volume z.v ≤ C*(q n).a := by
  obtain ⟨K,hK,hk⟩ := hk
  obtain ⟨J,hJ,hR⟩ := hR
  obtain ⟨G,hG,hH⟩ := hH
  obtain ⟨B,hB,hH'⟩ := hH'
  obtain ⟨C,hC,hgeom⟩ := ActiveReal.saddle_geometry r 0 hK
  let D := 1/(C*B)
  let U := C+C*J+C*J*G
  have hD : 0 < D := by unfold D; positivity
  have hU : 0 < U := by unfold U; positivity
  have hs₁ : Tendsto (fun n => ((q n).a:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
  have hs₂ := (tendsto_rpow_atTop (show 0 < (1/2:ℝ) by norm_num)).comp hs₁
  refine ⟨U,D,hU,hD,?_⟩
  filter_upwards [hk,hR,hH,hH',ActiveReal.eventually_regular ha hn hm 0,
    eventually_pow_le_aScale q ha hn ⟨G,hG,hH⟩ (ε:=1/2) (by norm_num),hs₂.eventually_ge_atTop (2*C)]
      with n hk hR hH hH' hreg hp hhead
  let x := q n
  have hp₁ : (x.a:ℝ)^(1/2:ℝ) ≤ x.aScale := by simpa only [show 1-(1/2:ℝ)=1/2 by norm_num] using hp.1
  have hp₂ : (x.a:ℝ)^(1/2:ℝ) ≤ x.scale := by simpa only [show 1-(1/2:ℝ)=1/2 by norm_num] using hp.2
  intro z
  have hL := (hreg x.a le_rfl).lower
  have hg := hgeom x z (hn n) hk hL (show -(0:ℝ) ≤ 0 by norm_num)
  have h₀ : -1/2 ≤ z.v 0 := by
    have he := (mul_le_mul_of_nonneg_left (hhead.trans hp₁ |>.trans hg.2.2.1)
      (neg_nonneg.mpr (z.neg 0).le))
    have hb := mul_le_mul_of_nonneg_left (width_upper z.neg 0) hC.le
    have hc' : (-z.v 0)*(2*C) ≤ C := he.trans (by simpa only [mul_left_comm, mul_assoc,mul_one] using hb)
    have he' : (2*(-z.v 0))*C ≤ 1*C := by convert hc' using 1 <;> ring
    linarith only [(mul_le_mul_iff_of_pos_right hC).mp he']
  have hlog : D*log x.a ≤ -z.v 0*(x.a:ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hg.2.2.2.1 (neg_nonneg.mpr (z.neg 0).le)
    have hp : 1 ≤ C*((-z.v 0)*x.aScale) := (width_lower z.neg 0).trans (hm.trans_eq (by ring))
    have hA : 0 < x.aScale := (rpow_pos_of_pos x.a_pos _).trans_le hp₁
    have hP : x.hScale*x.aScale = x.a := by unfold Configuration.hScale; exact div_mul_cancel₀ _ hA.ne'
    have h := mul_le_mul_of_nonneg_right hp (show 0 ≤ x.hScale by unfold Configuration.hScale; positivity)
    rw [one_mul,show C*((-z.v 0)*x.aScale)*x.hScale = C*((-z.v 0)*(x.hScale*x.aScale)) by ring,hP] at h
    unfold D
    rw [one_div,mul_comm,← div_eq_mul_inv,div_le_iff₀ (mul_pos hC hB)]
    exact hH'.trans ((mul_le_mul_of_nonneg_left h hB.le).trans_eq (by ring))
  have hcolor : width z.v (Fin.succ 0) ≤ U*log x.a := by
    have he := (colorScale_le_of_scale_le (hn n) hR).trans
      (mul_le_mul_of_nonneg_left hH hJ.le)
    have hh := (hg.2.2.2.2.1 (Fin.succ 0) (Fin.succ_ne_zero _)).trans (mul_le_mul_of_nonneg_left he hC.le)
    have hU' : C*J*G ≤ U := by unfold U; linarith only [hC,mul_pos hC hJ]
    exact hh.trans ((by ring : C*(J*(G*log x.a)) = (C*J*G)*log x.a).le.trans
      (mul_le_mul_of_nonneg_right hU' x.log_a_pos.le))
  have hclose₁ : (x.a:ℝ)^(1/2:ℝ) ≤ U*volume z.v := (hp₂.trans hg.1).trans
    (mul_le_mul_of_nonneg_right (show C ≤ U by unfold U; linarith only [mul_pos hC hJ,mul_pos (mul_pos hC hJ) hG]) z.volume_pos.le)
  have hclose₂ : volume z.v ≤ U*x.a := (hg.2.1.trans (mul_le_mul_of_nonneg_left hR hC.le)).trans
    ((by ring : C*(J*x.a) = (C*J)*x.a).le.trans
      (mul_le_mul_of_nonneg_right (show C*J ≤ U by unfold U; linarith only [hC,mul_pos (mul_pos hC hJ) hG]) x.a_pos.le))
  exact ⟨hL,h₀,hlog,hcolor,hclose₁,hclose₂⟩

end
end Foulkes.FixedScale.Transition
