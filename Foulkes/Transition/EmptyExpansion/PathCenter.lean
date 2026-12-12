import Foulkes.Transition.EmptyExpansion.LocalWindow
import Foulkes.Transition.EmptyComplex.Sequence

namespace Foulkes.FixedScale.Transition.EmptyExpansion

open Real Filter Topology Spatial EmptyMoments
open LargeBox (Phases)
noncomputable section

variable {r : ℕ}

/-- The actual count center over a real path extends to a common
inverse-logarithmic polydisc. Its tilt is uniformly within the
margin used by the count-moment estimates. -/
theorem center_and_tilt (q : CaseSequence r) (ref : ℕ → Sample r)
    (hr : Assembly.RangeData q)
    (hH' : UpperBound (fun n => log (q n).a) (fun n => (q n).hScale))
    {κ α : ℝ} {w : ℕ → ℝ → Fin (r+2) → ℝ} {s₀ : ℕ → ℝ → ℝ}
    (path : EmptyCurve.RealPath q ref κ α w s₀) {K : ℝ} (hK : 0 < K) {η : ℝ} (hη : 0 < η) :
    ∃ c > (0:ℝ), ∃ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1,
      let T := EmptyComplex.tiltBound (w n t) (κ*((q n).a:ℝ))
      T ≤ min (5*((q n).a:ℝ)^(-ε)) (η*slack (ref n).z.v (Fin.succ 0)) ∧
      Nonempty (EmptyComplex.Center (q n).a (q n).b t (ref n).z.v (w n t)
        (c/(log (q n).a)^2) (s₀ n t) (K*(q n).aScale) T) := by
  have hHead : ∀ᶠ n in atTop, 2^(r+3) < ActiveReal.loads (q n) 0 :=
    (ActiveReal.eventually_regular hr.large hr.normal hr.small 0).mono fun n hn => (hn (q n).a le_rfl).lower
  have hρ := ((tendsto_rpow_neg_atTop path.rate_pos).comp hr.a_large).eventually_le_const (by norm_num : (0:ℝ) < 1/4)
  have hStat : ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1,
      (∀ i, |w n t i-(path.reference n).v i| * width (path.reference n).v i ≤ 1/4) ∧
      2*κ*((q n).a:ℝ) ≤ ((q n).a:ℝ)-s₀ n t ∧
      interpolatedCountMean (q n).a (q n).b (fun i => exp (w n t i)) t
        (interpolatedCountTilt (q n).a (q n).b (w n t 0) t (s₀ n t)) = s₀ n t := by
    filter_upwards [path.point,hρ] with n hp hρ t ht
    have h := hp t ht
    exact ⟨fun i => (h.close i).trans hρ,by linarith only [h.count.2],h.mean⟩
  exact EmptyComplex.eventually_exists_center q path.reference w s₀
    hr.large hr.normal hr.colors hr.scale hr.horizon hH' hHead path.buffer_pos hK hη hStat

theorem eventually_center_of_realPath (q : CaseSequence r) (ref : ℕ → Sample r)
    (hr : Assembly.RangeData q)
    (hH' : UpperBound (fun n => log (q n).a) (fun n => (q n).hScale))
    {κ α : ℝ} {w : ℕ → ℝ → Fin (r+2) → ℝ} {s₀ : ℕ → ℝ → ℝ}
    (path : EmptyCurve.RealPath q ref κ α w s₀) {K : ℝ} (hK : 0 < K) :
    ∃ c > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1,
      let T := EmptyComplex.tiltBound (w n t) (κ*((q n).a:ℝ))
      T ≤ referenceCountGap (ref n).z.v/4 ∧
      Nonempty (EmptyComplex.Center (q n).a (q n).b t (ref n).z.v (w n t)
        (c/(log (q n).a)^2) (s₀ n t) (K*(q n).aScale) T) := by
  obtain ⟨c,hc,_,_,hC⟩ := center_and_tilt q ref hr hH' path hK (η:=1/16) (by norm_num)
  refine ⟨c,hc,hC.mono fun n h t ht => ?_⟩
  obtain ⟨hT,hE⟩ := h t ht
  refine ⟨?_,hE⟩
  refine (hT.trans (min_le_right _ _)).trans_eq ?_
  change 1/16*EmptyComplex.slack (ref n).z.v (Fin.succ 0) = _
  unfold referenceCountGap EmptyComplex.slack
  ring

/-- The common complex center satisfies the same moment and Taylor
certificates on every fixed power-sized subdisc of its domain. -/
theorem eventually_center_localCountWindow (q : CaseSequence r) (ref : ℕ → Sample r)
    (hr : Assembly.RangeData q)
    (hH' : UpperBound (fun n => log (q n).a) (fun n => (q n).hScale))
    {κ α : ℝ} {w : ℕ → ℝ → Fin (r+2) → ℝ} {s₀ : ℕ → ℝ → ℝ}
    (path : EmptyCurve.RealPath q ref κ α w s₀) (θ : ℕ → ℝ)
    (hθ : ∀ᶠ n in atTop, θ n ∈ Set.Icc (0:ℝ) 1) {K : ℝ} (hK : 0 < K) :
    ∃ c > (0:ℝ), ∃ εbound > (0:ℝ), ∀ ε ∈ Set.Ioc (0:ℝ) εbound, ∀ τ ∈ Set.Ioc (0:ℝ) ε,
      ∃ D F M : ℝ, 0 < D ∧ 0 < F ∧ 0 < M ∧ ∀ᶠ n in atTop,
        let ν := w n (θ n)
        let T := EmptyComplex.tiltBound ν (κ*((q n).a:ℝ))
        let R := c/(log (q n).a)^2
        let Ω := EmptySign.omega (q n) (ν 0) (s₀ n (θ n))
        ∃ C : EmptyComplex.Center (q n).a (q n).b (θ n) (ref n).z.v ν
          R (s₀ n (θ n)) (K*(q n).aScale) T,
          ∀ p ∈ EmptyComplex.actualDisk (ref n).z.v ν (((q n).a:ℝ)^(-τ)),
          ∀ V : Phases r, ‖V‖ ≤ ((q n).a:ℝ)^τ →
            LocalCountWindow (q n) (ref n) (θ n) p (C.s p) (C.xi p) V ε Ω D F M := by
  obtain ⟨c,hc,hCenter⟩ := eventually_center_of_realPath q ref hr hH' path hK
  obtain ⟨εbound,hεbound,hw⟩ := eventually_localCountWindow q ref hr hH' path θ hθ hK.le
  refine ⟨c,hc,εbound,hεbound,fun ε hε τ hτ => ?_⟩
  obtain ⟨D,F,M,hD,hF,hM,hWin⟩ := hw ε hε τ hτ
  have hDisk := EmptyComplex.eventually_powerDisk_subset_logDisk hr.a_large (fun n => (ref n).z.v) w
    (fun n => (ref n).z.neg) hc hτ.1
  refine ⟨D,F,M,hD,hF,hM,?_⟩
  filter_upwards [hWin,hCenter,hθ,hDisk] with n hWin hCenter hθ hDisk
  obtain ⟨hT,⟨C⟩⟩ := hCenter (θ n) hθ
  refine ⟨C,fun p hp V hV => ?_⟩
  have hp' := hDisk (θ n) hp
  have hs := C.s_mem p hp'
  rw [Metric.mem_ball,dist_eq_norm] at hs
  exact hWin p hp (C.s p) (C.xi p) hs.le
    (C.tilt_eq p hp') (C.count_eq p hp') ((C.xi_bound p hp').trans hT) V hV

end
end Foulkes.FixedScale.Transition.EmptyExpansion
