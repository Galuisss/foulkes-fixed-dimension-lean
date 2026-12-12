import Foulkes.Transition.EmptyMoments.Estimate
import Foulkes.Transition.EmptyComplex.Disk
import Foulkes.Transition.Scales

namespace Foulkes.FixedScale.Transition.EmptyMoments

open Finset Filter Topology Real Spatial
open LargeBox (Phases)

noncomputable section
variable {r : ℕ}

def referenceCountGap (v : Fin (r+2) → ℝ) := (1-exp (v (Fin.succ 0)))/4

private theorem exp_small_le_linear {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) : exp t ≤ 1+2*t := by
  have hp : 0 < 1-t := by linarith only [ht']
  have hh := inv_anti₀ hp (show 1-t ≤ exp (-t) from by linarith only [add_one_le_exp (-t)])
  rw [exp_neg,inv_inv] at hh
  refine hh.trans ?_
  rw [← one_div,div_le_iff₀ hp]
  nlinarith only [mul_nonneg ht (show 0 ≤ 1-2*t by linarith only [ht'])]

/-- The actual complex saddle polydisc supplies the radial conditions of
both Cauchy estimates without relabeling the short letters. -/
theorem momentWindow_of_actualDisk {q : Configuration r} (x : Sample r) (t : ℝ) (s ξ : ℂ)
    (ν : Fin (r+2) → ℝ) (p : Fin (r+2) → ℂ) (V : Phases r) (ht : 0 ≤ t) (ht' : t ≤ 1)
    {M C ε ρ : ℝ} (hC : 0 < C) (hVol : Spatial.volume x.z.v ≤ C*(q.a:ℝ)) (hε : 0 ≤ ε)
    (hV : ‖V‖ ≤ (q.a:ℝ)^ε) (hGap : (q.a:ℝ)^(-ε/4) ≤ referenceCountGap x.z.v)
    (hLarge : 2^(r+3) < x.w 0) (hTilt : -M ≤ x.u)
    (hν : ∀ i, |ν i-x.z.v i| ≤ EmptyComplex.slack x.z.v i/4)
    (hρ : ρ ≤ 1/8) (hp : p ∈ EmptyComplex.actualDisk x.z.v ν ρ)
    (hξ : ‖ξ‖+countRadius q.a ε ≤ referenceCountGap x.z.v/2)
    (hs : s = EmptyComplex.mean q.a q.b t p ξ) :
    MomentWindow q x t s ξ p V M C ε (referenceCountGap x.z.v) := by
  let v := x.z.v
  let δ := referenceCountGap v
  let R := countRadius q.a ε
  have hδ₀ : 0 < δ := div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (x.z.neg _))) (by norm_num)
  have hδ : δ ≤ 1/4 := by unfold δ referenceCountGap; linarith only [exp_pos (v (Fin.succ 0))]
  have hclosed := EmptyComplex.actualDisk_subset_closedDisk x.z.neg hρ hp
  have hspace (i : Fin (r+2)) : (p i).re ≤ inflate v i := by
    have h := (Complex.re_le_norm (p i-(ν i:ℂ))).trans (hclosed i)
    rw [Complex.sub_re,Complex.ofReal_re] at h
    have he := (le_abs_self _).trans (hν i)
    have hl : 0 ≤ 1-exp (v i) := sub_nonneg.mpr (exp_le_one_iff.mpr (x.z.neg i).le)
    change (p i).re-ν i ≤ 1/8*(1-exp (v i)) at h
    change ν i-v i ≤ (1-exp (v i))/4 at he
    unfold inflate Spatial.slack
    linarith only [h,he,hl]
  have hTiltSum : exp (ξ.re+R) ≤ 1+δ := by
    have he : ξ.re+R ≤ δ/2 := (add_le_add (Complex.re_le_norm ξ) (show R ≤ R from le_rfl)).trans hξ
    exact (exp_le_exp.mpr he).trans ((exp_small_le_linear (half_pos hδ₀).le (by linarith only [hδ])).trans_eq (by ring))
  have hLeft := diskPole_of_inflate q.a p ξ v x.z.neg x.z.strict.antitone hspace (R:=R) hTiltSum
  have hRight := diskPole_of_inflate q.b p ξ v x.z.neg x.z.strict.antitone hspace (R:=R) hTiltSum
  exact ⟨ht,ht',hC,hVol,hε,hV,hGap,hLarge,hTilt,hspace,
    hTiltSum.trans (by linarith only [hδ]),hLeft,hRight,hs.symm⟩

/-- Logarithmic color scale gives a subpolynomial lower bound on the
complex count gap. The count disk is smaller than that gap. -/
theorem eventually_referenceCountGap_dominates {q : CaseSequence r} (x : ℕ → Sample r)
    (ha : Tendsto (fun t ↦ (q t).a) atTop atTop) (hn : ∀ t, (q t).Normal)
    (hR : UpperBound (fun t ↦ (q t).scale) (fun t ↦ (q t).a))
    (hH : UpperBound (fun t ↦ (q t).hScale) (fun t ↦ log (q t).a))
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hVol : ∀ᶠ t in atTop, Spatial.volume (x t).z.v ≤ C*(q t).scale)
    (hLoad : ∀ᶠ t in atTop, (q t).m ≤ (x t).w 0) :
    ∀ᶠ t in atTop, ((q t).a:ℝ)^(-ε/4) ≤ referenceCountGap (x t).z.v ∧
      countRadius (q t).a ε ≤ referenceCountGap (x t).z.v/4 := by
  obtain ⟨A,hA,hR⟩ := hR
  obtain ⟨H,hH,hH'⟩ := hH
  let D := 8*C^2*A*H
  have hD : 0 < D := by unfold D; positivity
  have ha' := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha
  have hP := (isLittleO_log_rpow_atTop (show 0 < ε/4 by positivity)).tendsto_div_nhds_zero.comp ha'
  have hScale := (tendsto_rpow_atTop (show 0 < (1/2:ℝ)+7*ε/4 by positivity)).comp ha'
  filter_upwards [hVol,hLoad,hR,hH',hP.eventually (gt_mem_nhds (show 0 < 1/D by positivity)),
    hScale.eventually_ge_atTop (4:ℝ)] with t hVol hLoad hR hH' hP hScale
  let v := (x t).z.v
  let a : ℝ := (q t).a
  let δ := referenceCountGap v
  have ha₀ : 0 < a := (q t).a_pos
  have hδ : 0 < δ := div_pos (sub_pos.mpr (exp_lt_one_iff.mpr ((x t).z.neg _))) (by norm_num)
  have hColor := (colorScale_le_of_scale_le (hn t) hR).trans (mul_le_mul_of_nonneg_left hH' hA.le)
  have hWidth := reference_firstColorPole_inv_le (q t) v (x t).z.neg ((q t).normal_m_pos (hn t)) hVol
    (hLoad.trans ((x t).z.upper 0))
  have he : δ⁻¹ ≤ 8*C^2*colorScale (q t) := by
    have hh := mul_le_mul_of_nonneg_left hWidth (by norm_num : (0:ℝ) ≤ 4)
    unfold δ referenceCountGap colorScale Configuration.aScale
    rw [inv_div,div_eq_mul_inv,div_div_eq_mul_div]
    refine hh.trans_eq ?_
    ring
  have hW : δ⁻¹ ≤ D*log a := he.trans ((mul_le_mul_of_nonneg_left hColor (by positivity)).trans_eq (by unfold D a; ring))
  have hP' : log a ≤ (1/D)*a^(ε/4) := (div_le_iff₀ (rpow_pos_of_pos ha₀ _)).mp hP.le
  have hT : δ⁻¹ ≤ a^(ε/4) := hW.trans ((mul_le_mul_of_nonneg_left hP' hD.le).trans_eq (by field_simp [hD.ne']))
  have hδ₁ : a^(-ε/4) ≤ δ := by
    rw [show (-ε/4:ℝ) = -(ε/4) by ring,rpow_neg ha₀.le]
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hδ) hT
  refine ⟨hδ₁,?_⟩
  refine le_trans ?_ (div_le_div_of_nonneg_right hδ₁ (by norm_num))
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),countRadius]
  have hScale' := mul_le_mul_of_nonneg_right hScale (rpow_nonneg ha₀.le (-(1/2+2*ε)))
  change 4*a^(-(1/2+2*ε)) ≤ a^(1/2+7*ε/4)*a^(-(1/2+2*ε)) at hScale'
  rw [← rpow_add ha₀] at hScale'
  rw [mul_comm _ (4:ℝ)]
  exact hScale'.trans_eq (show a^(1/2+7*ε/4+-(1/2+2*ε)) = a^(-ε/4) by congr 1; ring)

/-- The count disk bounds hold uniformly at the allowed complex saddle
parameters and spatial phases of the sequence. -/
theorem eventually_momentWindow_of_reference {q : CaseSequence r} (x : ℕ → Sample r)
    (ha : Tendsto (fun t ↦ (q t).a) atTop atTop) (hn : ∀ t, (q t).Normal)
    (hR : UpperBound (fun t ↦ (q t).scale) (fun t ↦ (q t).a))
    (hH : UpperBound (fun t ↦ (q t).hScale) (fun t ↦ log (q t).a))
    {M C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hReg : Regime x M)
    (hVol : ∀ᶠ t in atTop, Spatial.volume (x t).z.v ≤ C*(q t).scale)
    (hLoad : ∀ᶠ t in atTop, (q t).m ≤ (x t).w 0) :
    ∃ D > 0, ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ ν : Fin (r+2) → ℝ,
      (∀ i, |ν i-(x n).z.v i| ≤ EmptyComplex.slack (x n).z.v i/4) →
      ∀ ρ ≤ (1:ℝ)/8, ∀ p ∈ EmptyComplex.actualDisk (x n).z.v ν ρ,
      ∀ ξ : ℂ, ‖ξ‖ ≤ referenceCountGap (x n).z.v/4 →
      ∀ V : Phases r, ‖V‖ ≤ ((q n).a:ℝ)^ε →
      MomentWindow (q n) (x n) t (EmptyComplex.mean (q n).a (q n).b t p ξ) ξ p V M D ε
        (referenceCountGap (x n).z.v) := by
  have hG := eventually_referenceCountGap_dominates x ha hn hR hH hC hε hVol hLoad
  obtain ⟨A,hA,hR⟩ := hR
  refine ⟨C*A,mul_pos hC hA,?_⟩
  filter_upwards [hR,hVol,hG,hReg.regular] with n hr hv hg hreg
  intro t ht ν hν ρ hρ p hp ξ hξ V hV
  have hV' := hv.trans (mul_le_mul_of_nonneg_left hr hC.le)
  have hVol' : Spatial.volume (x n).z.v ≤ (C*A)*(q n).a := hV'.trans_eq (by ring)
  have hξ' : ‖ξ‖+countRadius (q n).a ε ≤ referenceCountGap (x n).z.v/2 := by linarith only [hξ,hg.2]
  exact momentWindow_of_actualDisk (x n) t _ ξ ν p V ht.1 ht.2 (mul_pos hC hA) hVol' hε.le
    hV hg.1 hreg.1 hreg.2 hν hρ hp hξ' rfl

end
end Foulkes.FixedScale.Transition.EmptyMoments
