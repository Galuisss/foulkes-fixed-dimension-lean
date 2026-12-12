import Foulkes.Transition.EmptyStationaryPoint
import Foulkes.Transition.AxisSpatialCurvature
import Foulkes.Transition.PositiveColorHessian

namespace Foulkes.FixedScale.Transition.EmptyCurve

open Finset Real ContinuousLinearMap Set
open scoped BigOperators Classical ContDiff
noncomputable section

/-- Spatial log radii, real count, and log count radius. -/
abbrev Coordinates (r : ℕ) := (Fin (r+2) → ℝ) × ℝ × ℝ

/-- The stationary equations with a sign reversal in the real count component. -/
def residual {r : ℕ} (x : Configuration r) (W : Fin (r+2) → ℝ)
    (t : ℝ) (z : Coordinates r) : Coordinates r :=
  (mixedSpatialLoad x t z.2.1 z.2.2 z.1 - W,
    z.2.2 - interpolatedCountTilt x.a x.b (z.1 0) t z.2.1,
    interpolatedCountMean x.a x.b (fun k => exp (z.1 k)) t z.2.2 - z.2.1)

def pair {r : ℕ} (d : Coordinates r) : Coordinates r →L[ℝ] ℝ :=
  (∑ k, d.1 k • (ContinuousLinearMap.proj k).comp
    (ContinuousLinearMap.fst ℝ _ _)) +
    (d.2.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _)) +
    (d.2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _))

theorem pair_apply {r : ℕ} (d z : Coordinates r) :
    pair d z = (∑ k, d.1 k*z.1 k)+d.2.1*z.2.1+d.2.2*z.2.2 := by
  simp [pair]

private theorem analyticAt_binaryDensity_neg {v : ℝ} (hv : v < 0) :
    AnalyticAt ℝ binaryDensity v :=
  analyticAt_rexp.div (analyticAt_const.sub analyticAt_rexp) (sub_ne_zero.mpr (exp_lt_one_iff.mpr hv).ne')

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem analyticAt_axisLoads {v s : E → ℝ} {p : E}
    (hv : AnalyticAt ℝ v p) (hs : AnalyticAt ℝ s p) (hv₀ : v p < 0)
    (d n : ℕ) (hs₀ : s p < (n:ℝ)+1) :
    AnalyticAt ℝ (fun u => axisSpatialLoad d n (v u) (s u)) p ∧
      AnalyticAt ℝ (fun u => axisCountDeriv (v u) d n (s u)) p := by
  have hd (i : ℕ) :
      AnalyticAt ℝ (fun u => binaryDensity (v u*((i:ℝ)+1))) p := by
    let f (u : E) := v u*((i:ℝ)+1)
    have hf : AnalyticAt ℝ f p := hv.mul analyticAt_const
    have hf₀ : f p < 0 := mul_neg_of_neg_of_pos hv₀ (by positivity : 0 < (i:ℝ)+1)
    exact (analyticAt_binaryDensity_neg hf₀).comp (f:=f) hf
  have hn (i : ℕ) :
      AnalyticAt ℝ (fun u => binaryDensity (v u*((n:ℝ)+i-s u+1))) p := by
    have hpos : 0 < (n:ℝ)+i-s p+1 := by linarith only [hs₀, Nat.cast_nonneg (α:=ℝ) i]
    let f (u : E) := v u*((n:ℝ)+i-s u+1)
    have hf : AnalyticAt ℝ f p := hv.mul ((analyticAt_const.sub hs).add analyticAt_const)
    exact (analyticAt_binaryDensity_neg (mul_neg_of_neg_of_pos hv₀ hpos : f p < 0)).comp (f:=f) hf
  constructor
  · unfold axisSpatialLoad
    apply ContDiffAt.analyticAt
    apply ContDiffAt.sum
    intro i _
    exact ((analyticAt_const.mul (hd i)).sub
      (((analyticAt_const.sub hs).add analyticAt_const).mul (hn i))).contDiffAt
  · unfold axisCountDeriv
    refine hv.mul (ContDiffAt.analyticAt ?_)
    exact ContDiffAt.sum fun i _ => (hn i).contDiffAt

private theorem analyticAt_positiveWeightedLoad {r d : ℕ}
    {w : E → Fin (r+2) → ℝ} {ξ : E → ℝ} {p : E}
    (hw : AnalyticAt ℝ w p) (hξ : AnalyticAt ℝ ξ p)
    (hz : ∀ i : PositiveAlphabet r d, ξ p+positiveSpatialLog i (w p) < 0)
    (weight : PositiveAlphabet r d → ℝ) :
    AnalyticAt ℝ (fun u => ∑ i : PositiveAlphabet r d,
      weight i*binaryDensity (ξ u+positiveSpatialLog i (w u))) p := by
  apply ContDiffAt.analyticAt
  apply ContDiffAt.sum
  intro i _
  let f (u : E) := ξ u+positiveSpatialLog i (w u)
  have h : AnalyticAt ℝ f p := hξ.add (((positiveSpatialLog i).analyticAt (w p)).comp hw)
  exact (analyticAt_const.mul ((analyticAt_binaryDensity_neg (hz i)).comp (f:=f) h)).contDiffAt

theorem analyticAt_residual {r : ℕ} (x : Configuration r) (W : Fin (r+2) → ℝ)
    {t : ℝ} {z : Coordinates r} (hw : z.1 0 < 0)
    (ha : z.2.1 < (x.a:ℝ)+1) (hb : z.2.1 < (x.b:ℝ)+1)
    (hp : ∀ i : PositiveAlphabet r x.a, z.2.2+positiveSpatialLog i z.1 < 0)
    (hq : ∀ i : PositiveAlphabet r x.b, z.2.2+positiveSpatialLog i z.1 < 0) :
    AnalyticAt ℝ (fun p : ℝ × Coordinates r => residual x W p.1 p.2) (t,z) := by
  let w (p : ℝ × Coordinates r) := p.2.1
  let s (p : ℝ × Coordinates r) := p.2.2.1
  let ξ (p : ℝ × Coordinates r) := p.2.2.2
  let v (p : ℝ × Coordinates r) := w p 0
  have hT : AnalyticAt ℝ (fun p : ℝ × Coordinates r => p.1) (t,z) := analyticAt_fst
  have hU := (analyticAt_const (v:= (1:ℝ)) (x:=(t,z))).sub hT
  have hW : AnalyticAt ℝ w (t,z) := analyticAt_fst.comp analyticAt_snd
  have hS : AnalyticAt ℝ s (t,z) := analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have hξ : AnalyticAt ℝ ξ (t,z) := analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  have hV : AnalyticAt ℝ v (t,z) := (analyticAt_pi_iff.mp hW) 0
  have hA := analyticAt_axisLoads hV hS hw x.a x.b hb
  have hB := analyticAt_axisLoads hV hS hw x.b x.a ha
  have hLoad {d : ℕ} (h : ∀ i : PositiveAlphabet r d, ξ (t,z)+positiveSpatialLog i (w (t,z)) < 0)
      (k : Fin (r+2)) :
      AnalyticAt ℝ (fun p => positiveSpatialLoad d (w p) (ξ p) k) (t,z) :=
    analyticAt_positiveWeightedLoad hW hξ h (fun i => i.val.2.val k)
  have hMean {d : ℕ} (h : ∀ i : PositiveAlphabet r d, ξ (t,z)+positiveSpatialLog i (w (t,z)) < 0) :
      AnalyticAt ℝ (fun p => positiveCountMean d (fun k => exp (w p k)) (ξ p)) (t,z) := by
    simpa only [positiveCountMean, binaryDensity, exp_add, exp_positiveSpatialLog, one_mul] using
      analyticAt_positiveWeightedLoad hW hξ h (fun _ => 1)
  apply AnalyticAt.prod _ (AnalyticAt.prod _ _)
  · apply analyticAt_pi_iff.mpr
    intro k
    have hAxis : AnalyticAt ℝ (fun p : ℝ × Coordinates r => if k=0 then
        (1-p.1)*axisSpatialLoad x.a x.b (v p) (s p)+p.1*axisSpatialLoad x.b x.a (v p) (s p)
        else 0) (t,z) := by
      by_cases hk : k=0
      · simp only [hk, ite_true]
        exact (hU.mul hA.1).add (hT.mul hB.1)
      · simpa only [hk, ite_false] using (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ × Coordinates r => (0:ℝ)) (t,z))
    exact ((hAxis.add (hU.mul (hLoad hp k))).add (hT.mul (hLoad hq k))).sub analyticAt_const
  · exact hξ.sub ((hU.mul hA.2).add (hT.mul hB.2))
  · exact ((hU.mul (hMean hp)).add (hT.mul (hMean hq))).sub hS

end
end Foulkes.FixedScale.Transition.EmptyCurve
