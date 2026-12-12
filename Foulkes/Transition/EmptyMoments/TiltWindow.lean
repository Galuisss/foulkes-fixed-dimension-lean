import Foulkes.Transition.EmptyMoments.Uniform
import Foulkes.Transition.EmptyComplex.Center

namespace Foulkes.FixedScale.Transition.EmptyMoments

open Finset Filter Topology Real Spatial

noncomputable section
variable {r : ℕ}

/-- The count-center continuation has a smaller count tilt than the
positive-color pole on the logarithmic horizon. -/
theorem eventually_tiltBound_le_referenceCountGap {q : CaseSequence r} (x : ℕ → Sample r)
    (ha : Tendsto (fun t ↦ (q t).a) atTop atTop) (hn : ∀ t, (q t).Normal)
    (hR : UpperBound (fun t ↦ (q t).scale) (fun t ↦ (q t).a))
    (hH : UpperBound (fun t ↦ (q t).hScale) (fun t ↦ log (q t).a))
    {C κ B : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hB : 0 < B)
    (hV : ∀ᶠ t in atTop, volume (x t).z.v ≤ C*(q t).scale)
    (hLoad : ∀ᶠ t in atTop, (q t).m ≤ (x t).w 0)
    (hHead : ∀ᶠ t in atTop, width (x t).z.v 0 ≤ C*(q t).aScale)
    (hHorz : ∀ᶠ t in atTop, B*log (q t).a ≤ (q t).hScale) :
    ∀ᶠ n in atTop, ∀ ν : Fin (r+2) → ℝ,
      ν 0 ≤ (x n).z.v 0/2 → ∀ g : ℝ, κ*(q n).a ≤ g →
        EmptyComplex.tiltBound ν g ≤ referenceCountGap (x n).z.v/4 := by
  let e := κ*B/(4*C)
  have he : 0 < e := by unfold e; positivity
  let ε := 2*e
  have hε : 0 < ε := by unfold ε; positivity
  have hScale := (tendsto_rpow_atTop (show 0 < e-ε/4 by unfold ε; linarith only [he])).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp ha)
  have hGap := eventually_referenceCountGap_dominates x ha hn hR hH hC hε hV hLoad
  filter_upwards [hGap,hScale.eventually_ge_atTop (20:ℝ),hHead,hHorz] with n hGap hScale hHead hh
  intro ν hν g hg
  let q₀ := q n
  let v := (x n).z.v
  let A := q₀.aScale
  have hA : 0 < A := div_pos (q₀.normal_m_pos (hn n)) q₀.scale_pos
  have hA' : 0 < C*A := mul_pos hC hA
  have hAxis : 1/(C*A) ≤ -v 0 := by
    apply (div_le_iff₀ hA').mpr
    exact (width_lower (x n).z.neg 0).trans (mul_le_mul_of_nonneg_left hHead (neg_nonneg.mpr ((x n).z.neg 0).le))
  have hν' : ν 0 ≤ -(1/(2*C*A)) := by
    have hh : 1/(2*C*A) = (1/(C*A))/2 := by ring
    change ν 0 ≤ v 0/2 at hν
    linarith only [hν,hAxis,hh]
  have hν₀ : ν 0 < 0 := hν.trans_lt (div_neg_of_neg_of_pos ((x n).z.neg 0) (by norm_num))
  have hg' : 0 ≤ g := (mul_pos hκ q₀.a_pos).le.trans hg
  have hU : ν 0*g/2 ≤ -e*log q₀.a := by
    have he₁ := mul_le_mul_of_nonpos_left hg hν₀.le
    have he₂ := mul_le_mul_of_nonneg_right hν' (mul_nonneg hκ.le q₀.a_pos.le)
    have he₃ : -(1/(2*C*A))*(κ*(q₀.a:ℝ))/2 = -(κ/(4*C))*q₀.hScale := by
      unfold Configuration.hScale A
      ring
    have he₄ : -(κ/(4*C))*q₀.hScale ≤ -e*log q₀.a := by
      have hcoef : -(κ/(4*C)) ≤ 0 := neg_nonpos.mpr (div_nonneg hκ.le (by positivity))
      refine (mul_le_mul_of_nonpos_left hh hcoef).trans_eq ?_
      unfold e q₀
      ring
    exact (div_le_div_of_nonneg_right (he₁.trans he₂) (by norm_num)).trans (he₃.le.trans he₄)
  have hTilt : EmptyComplex.tiltBound ν g ≤ 5*(q₀.a:ℝ)^(-e) := by
    unfold EmptyComplex.tiltBound
    rw [rpow_def_of_pos q₀.a_pos]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hU.trans_eq (by ring))) (by norm_num)
  have hg₁ : 5*(q₀.a:ℝ)^(-e) ≤ (q₀.a:ℝ)^(-ε/4)/4 := by
    have he := mul_le_mul_of_nonneg_right hScale (rpow_nonneg q₀.a_pos.le (-e))
    change 20*(q₀.a:ℝ)^(-e) ≤ (q₀.a:ℝ)^(e-ε/4)*(q₀.a:ℝ)^(-e) at he
    rw [← rpow_add q₀.a_pos,show e-ε/4+-e = -ε/4 by ring] at he
    linarith only [he]
  exact hTilt.trans (hg₁.trans (div_le_div_of_nonneg_right hGap.1 (by norm_num)))

end
end Foulkes.FixedScale.Transition.EmptyMoments
