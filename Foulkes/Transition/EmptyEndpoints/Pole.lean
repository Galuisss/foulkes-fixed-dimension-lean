import Foulkes.Transition.EmptyCountPole
import Foulkes.Transition.Scales
import Foulkes.FixedScale.Spatial.Inflation

namespace Foulkes.FixedScale.Transition.EmptyEndpoints

open Finset Filter Topology Real Spatial

noncomputable section

/-- A relative displacement from the nonempty reference saddle leaves
the inverse positive-color pole at most logarithmic. -/
theorem eventually_pole_lower_of_reference {r : ℕ} (q : CaseSequence r)
    (v : ℕ → Fin (r+2) → ℝ)
    (ha : Tendsto (fun t ↦ (q t).a) atTop atTop) (hn : ∀ t, (q t).Normal)
    (hR : UpperBound (fun t ↦ (q t).scale) (fun t ↦ (q t).a))
    (hH : UpperBound (fun t ↦ (q t).hScale) (fun t ↦ log (q t).a))
    {C : ℝ} (hC : 0 < C)
    (hRef : ∀ᶠ t in atTop, (∀ i, v t i < 0) ∧ volume (v t) ≤ C*(q t).scale ∧
      (q t).m ≤ 2*(width (v t) 0-1)*volume (v t)) :
    ∀ᶠ t in atTop, ∀ w : Fin (r+2) → ℝ, (∀ i, w i < 0) →
      ∀ i : Fin (r+1), w i.succ ≤ inflate (v t) i.succ → ((q t).a:ℝ)^(-1/4:ℝ) ≤ 1-exp (w i.succ) := by
  obtain ⟨A,hA,hR⟩ := hR
  obtain ⟨H,hH,hH'⟩ := hH
  let D := 4*C^2*A*H
  have hD : 0 < D := by unfold D; positivity
  have ha' := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero.comp ha'
  filter_upwards [hRef,hR,hH',hlog.eventually (gt_mem_nhds (show 0 < 1/D by positivity))]
    with t href hScale hHours hlog'
  intro w hw i hw₁
  let x := q t
  have hm := x.normal_m_pos (hn t)
  have hColor := (colorScale_le_of_scale_le (hn t) hScale).trans (mul_le_mul_of_nonneg_left hHours hA.le)
  have hv := reference_colorWidthProd_le x (v t) href.1 hm href.2.1 href.2.2
  have hVol : width (v t) i.succ ≤ 2*C^2*x.scale^2/x.m := by
    refine le_trans ?_ hv
    rw [← mul_prod_erase _ _ (mem_univ i)]
    exact le_mul_of_one_le_right ((zero_le_one.trans (width_ge href.1 _)))
      (one_le_prod₀ fun j _ ↦ width_ge href.1 _)
  have he : width w i.succ ≤ 2*width (v t) i.succ := by
    unfold width
    have hInv : (1-exp (w i.succ))⁻¹ ≤ (1-exp (inflate (v t) i.succ))⁻¹ :=
      inv_anti₀ (sub_pos.mpr (exp_lt_one_iff.mpr (inflate_neg href.1 _)))
        (sub_le_sub_left (exp_le_exp.mpr hw₁) 1)
    exact hInv.trans (width_inflate href.1 _)
  have hV : width w i.succ ≤ 4*C^2*colorScale x := by
    refine (he.trans (mul_le_mul_of_nonneg_left hVol (by norm_num))).trans_eq ?_
    unfold colorScale Configuration.aScale
    simp only [div_div_eq_mul_div]
    ring
  have hW : width w i.succ ≤ D * log x.a := by
    refine hV.trans ((mul_le_mul_of_nonneg_left hColor (show 0 ≤ 4*C^2 by positivity)).trans_eq ?_)
    unfold D x
    ring
  have hlog'' : log x.a ≤ (1/D)*(x.a:ℝ)^(1/4:ℝ) :=
    (div_le_iff₀ (rpow_pos_of_pos x.a_pos _)).mp hlog'.le
  have hP : width w i.succ ≤ (x.a:ℝ)^(1/4:ℝ) := hW.trans
    ((mul_le_mul_of_nonneg_left hlog'' hD.le).trans_eq (by field_simp [hD.ne']))
  have hp : 0 < 1-exp (w i.succ) := sub_pos.mpr (exp_lt_one_iff.mpr (hw _))
  rw [show (-1/4:ℝ)=-(1/4) by ring,rpow_neg x.a_pos.le]
  simpa only [width,inv_inv] using inv_anti₀ (inv_pos.mpr hp) hP

end
end Foulkes.FixedScale.Transition.EmptyEndpoints
