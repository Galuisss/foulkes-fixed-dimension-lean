import Foulkes.Transition.EmptyEndpoints.Cutoff
import Foulkes.Transition.ReferenceChart
import Foulkes.Transition.ActiveReal.Basic

namespace Foulkes.FixedScale.Transition.EmptyEndpoints

open Finset Filter Topology Real Spatial

noncomputable section

/-- A bounded real reference chart supplies the pole and sign conditions
of the endpoint data directly. -/
theorem mixedEndpointData_of_referenceChart {r : ℕ} (q : Configuration r)
    (W ref : Fin (r+2) → ℝ) (z : ℝ → Fin (r+2) → ℝ) (s : ℝ → ℝ)
    {κ : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hW : ∀ i, endpointWeights q i ≤ W i)
    (href : ∀ i, ref i < 0) (hz : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i, |z t i| ≤ 1/2)
    (hCount : ∀ t ∈ Set.Icc (0:ℝ) 1, s t ∈ Set.Icc (0:ℝ) ((⌊(1-κ)*(q.a:ℝ)⌋₊:ℕ):ℝ))
    (hMean : ∀ t ∈ Set.Icc (0:ℝ) 1,
      interpolatedCountMean q.a q.b (fun i ↦ exp (referenceChart ref (z t) i)) t 0 ≤ (1-2*κ)*(q.a:ℝ))
    (hStat : ∀ t ∈ Set.Icc (0:ℝ) 1, interpolatedCountMean q.a q.b
      (fun i ↦ exp (referenceChart ref (z t) i)) t
      (interpolatedCountTilt q.a q.b (referenceChart ref (z t) 0) t (s t)) = s t) :
    MixedEndpointData q ⌊(1-κ)*(q.a:ℝ)⌋₊ W ref (fun t ↦ referenceChart ref (z t)) s κ := by
  refine mixedEndpointData_of_cutoff _ _ _ _ _ hκ hκ₁ hW ?_ ?_ hCount hMean hStat
  · intro t ht i
    exact ((referenceChart_width_comparable ref (z t) href (hz t ht) i).2.1).trans_lt (by linarith only [href i])
  · intro t ht i
    unfold referenceChart inflate slack
    have h := mul_le_mul_of_nonneg_left ((le_abs_self (z t i.succ)).trans (hz t ht i.succ))
      (sub_nonneg.mpr (exp_le_one_iff.mpr (href i.succ).le))
    linarith only [h]

/-- Reference bounds obtained from the actual finite nonempty spatial
load at its minimizing contour. -/
theorem reference_bounds_of_nonempty {r : ℕ} (q : Configuration r) (v : Fin (r+2) → ℝ)
    (hv : ∀ i, v i < 0) (hfit : Fits v q.a) (hhead : -1 ≤ v 0)
    (hload : ∀ i, load (parts (r+2) q.a 1) 0 v i = (q.rows i.succ:ℝ)) :
    (∀ i, v i < 0) ∧ volume v ≤ max (Saddle.lowerConstant r 0) ((2:ℝ)^(r+2))*q.scale ∧
      q.m ≤ 2*(width v 0-1)*volume v := by
  have h := nonemptyReference_width_volume q v hv hfit hhead hload
  exact ⟨hv,h.2.2,(h.1 0).1⟩

/-- The centered nonsingleton reference samples provide the same pole
controls with their shifted loads. -/
theorem reference_bounds_of_samples {r : ℕ} (q : CaseSequence r) (v : ℕ → Sample r)
    {M : ℝ} (hReg : Regime v M) (hLoads : ∀ᶠ t in atTop, (v t).w = ActiveReal.loads (q t)) :
    ∃ C > 0, ∀ᶠ t in atTop, (∀ i, (v t).z.v i < 0) ∧ volume (v t).z.v ≤ C*(q t).scale ∧
      (q t).m ≤ 2*(width (v t).z.v 0-1)*volume (v t).z.v := by
  let C := Saddle.volumeConstant r M*(r+3:ℝ)
  have hc : 0 < C := mul_pos (Saddle.volumeConstant_pos r M) (by positivity)
  refine ⟨C,hc,?_⟩
  filter_upwards [hReg.regular,hLoads] with t hReg hEq
  obtain ⟨Q,hQ,_,hQ'⟩ := ActiveReal.loads_scale (q t)
  rw [← hEq] at hQ
  have hv := ((v t).z.volume_le hQ hReg.1 hReg.2).trans
    (mul_le_mul_of_nonneg_left hQ' (Saddle.volumeConstant_pos r M).le)
  have hload := (ActiveReal.loads_bounds (q t) 0).1
  rw [← hEq] at hload
  exact ⟨(v t).z.neg,hv.trans_eq (by unfold C; ring),(hload.trans ((v t).z.upper 0))⟩

end
end Foulkes.FixedScale.Transition.EmptyEndpoints
