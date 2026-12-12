import Foulkes.Transition.EmptyMoments.DiskWindow

namespace Foulkes.FixedScale.Transition.EmptyMoments

open Finset Filter Topology Real Spatial
open LargeBox (Phases)

noncomputable section
variable {r : ℕ}

theorem color_ratio_prod_le_reference (q : Configuration r) (x : Sample r)
    (p : Fin (r+2) → ℂ) {C : ℝ} (_hC : 0 < C) (hm : 0 < q.m)
    (hVol : volume x.z.v ≤ C*q.scale) (hLoad : q.m ≤ x.w 0)
    (hp : ∀ i, (p i).re ≤ inflate x.z.v i)
    (hsep : ∀ i : Fin (r+1), (p i.succ).re/2 ≤ (p 0).re) :
    (∏ i : Fin (r+1), (1-exp ((p i.succ).re-(p 0).re))⁻¹) ≤
      (2:ℝ)^(2*(r+1)+1)*C^2*colorScale q := by
  let v (i : Fin (r+2)) := (p i).re
  have hv (i : Fin (r+2)) : v i < 0 := (hp i).trans_lt (inflate_neg x.z.neg i)
  have hC₁ := colorRatioProduct_le_widthProd v hv hsep
  have hC₂ := reference_colorWidthProd_le q x.z.v x.z.neg hm hVol (hLoad.trans (x.z.upper 0))
  have hw (i : Fin (r+1)) : width v i.succ ≤ 2*width x.z.v i.succ := by
    have he : width v i.succ ≤ width (inflate x.z.v) i.succ := by
      unfold width
      exact inv_anti₀ (sub_pos.mpr (exp_lt_one_iff.mpr (inflate_neg x.z.neg _)))
        (sub_le_sub_left (exp_le_exp.mpr (hp _)) 1)
    exact he.trans (width_inflate x.z.neg _)
  have he : (∏ i : Fin (r+1), width v i.succ) ≤ (2:ℝ)^(r+1)*∏ i : Fin (r+1), width x.z.v i.succ := by
    refine (prod_le_prod₀ (fun i _ ↦ zero_le_one.trans (width_ge hv _)) (fun i _ ↦ hw i)).trans_eq ?_
    simp only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  refine hC₁.trans ((mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left hC₂ (by positivity))) (by positivity)).trans_eq ?_)
  unfold colorScale Configuration.aScale
  rw [div_div_eq_mul_div,show 2*(r+1)+1=(r+1)+(r+1)+1 by omega,
    pow_succ (2:ℝ) ((r+1)+(r+1)),pow_add (2:ℝ) (r+1) (r+1)]
  ring

/-- The complex shell color factor is logarithmic whenever the two
transition scales satisfy their global bounds. -/
theorem eventually_color_ratio_prod_le_log (q : CaseSequence r) (x : ℕ → Sample r)
    (hn : ∀ t, (q t).Normal) (hR : UpperBound (fun t ↦ (q t).scale) (fun t ↦ (q t).a))
    (hH : UpperBound (fun t ↦ (q t).hScale) (fun t ↦ log (q t).a))
    {C : ℝ} (hC : 0 < C) (hV : ∀ᶠ t in atTop, volume (x t).z.v ≤ C*(q t).scale)
    (hLoad : ∀ᶠ t in atTop, (q t).m ≤ (x t).w 0) :
    ∃ D > 0, ∀ᶠ t in atTop, ∀ p : Fin (r+2) → ℂ,
      (∀ i, (p i).re ≤ inflate (x t).z.v i) →
      (∀ i : Fin (r+1), (p i.succ).re/2 ≤ (p 0).re) →
      (∏ i : Fin (r+1), (1-exp ((p i.succ).re-(p 0).re))⁻¹) ≤ D*log (q t).a := by
  obtain ⟨A,hA,hR⟩ := hR
  obtain ⟨H,hH,hH'⟩ := hH
  let D := (2:ℝ)^(2*(r+1)+1)*C^2*A*H
  refine ⟨D,by unfold D; positivity,?_⟩
  filter_upwards [hR,hH',hV,hLoad] with t hr hh hv hl
  intro p hp hsep
  have hColor := (colorScale_le_of_scale_le (hn t) hr).trans (mul_le_mul_of_nonneg_left hh hA.le)
  refine (color_ratio_prod_le_reference (q t) (x t) p hC ((q t).normal_m_pos (hn t)) hv hl hp hsep).trans ?_
  exact (mul_le_mul_of_nonneg_left hColor (show 0 ≤ (2:ℝ)^(2*(r+1)+1)*C^2 by positivity)).trans_eq (by unfold D; ring)

end
end Foulkes.FixedScale.Transition.EmptyMoments
