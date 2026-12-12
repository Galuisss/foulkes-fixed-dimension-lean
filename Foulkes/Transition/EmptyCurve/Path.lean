import Foulkes.Transition.EmptyCurve.Certificate
import Foulkes.Transition.EmptyReferenceSample
import Foulkes.Transition.EmptyEndpoints.Chart
import Foulkes.Transition.EmptySign.Medium

namespace Foulkes.FixedScale.Transition.EmptyCurve

open Real Filter Topology Set Spatial Foulkes.Finite
open scoped Topology
noncomputable section

def cutoff {r : ℕ} (q : Configuration r) (κ : ℝ) : ℕ := ⌊(1-κ)*(q.a:ℝ)⌋₊

def tilt {r : ℕ} (q : Configuration r) (w : Fin (r+2) → ℝ) (s θ : ℝ) : ℝ :=
  interpolatedCountTilt q.a q.b (w 0) θ s

/-- Real stationary point with the uniform displacement and tilt controls. -/
structure PathPoint {r : ℕ} (q : Configuration r) (z : Sample r) (κ ε θ : ℝ)
    (w : Fin (r+2) → ℝ) (s : ℝ) : Prop where
  neg : ∀ i, w i < 0
  count : s ∈ Ioo (0:ℝ) ((1-2*κ)*q.a)
  mean : interpolatedCountMean q.a q.b (fun i => exp (w i)) θ (tilt q w s θ) = s
  loads : ∀ i, mixedSpatialLoad q θ s (tilt q w s θ) w i = z.w i
  close : ∀ i, |w i-z.z.v i| * width z.z.v i ≤ (q.a:ℝ)^(-ε)
  small_tilt : |tilt q w s θ| ≤ 4*((q.a:ℝ)^(-ε))^2

/-- Reference samples and exact stationary curves for the empty-count regime. -/
structure RealPath {r : ℕ} (q : CaseSequence r) (z : ℕ → Sample r) (κ ε : ℝ)
    (w : ℕ → ℝ → Fin (r+2) → ℝ) (s : ℕ → ℝ → ℝ) : Prop where
  buffer_pos : 0 < κ
  buffer_le : κ ≤ 1/8
  rate_pos : 0 < ε
  degree : ∀ n, (z n).d = (q n).a
  reference_tilt : ∀ n, (z n).u = 0
  index : ∀ n, (z n).L = ActiveReal.indices (q n)
  point : ∀ᶠ n in atTop, ∀ θ ∈ Icc (0:ℝ) 1, PathPoint (q n) (z n) κ ε θ (w n θ) (s n θ)
  count_lower : ∃ p > (0:ℝ), ∀ᶠ n in atTop, ∀ θ ∈ Icc (0:ℝ) 1, p*(q n).scale ≤ s n θ
  stationary : ∀ᶠ n in atTop, ∀ θ ∈ Icc (0:ℝ) 1,
    HasDerivAt (fun u => EmptyEndpoints.action (q n) (z n).w (w n u) (s n u) u)
      (-(actualInsertion (q n) (w n θ) (s n θ) θ)) θ

theorem PathPoint.countPoint {r : ℕ} {q : Configuration r} {z : Sample r} {κ ε θ : ℝ}
    {w : Fin (r+2) → ℝ} {s : ℝ} (h : PathPoint q z κ ε θ w s)
    (hκ : 0 ≤ κ) (hθ : θ ∈ Icc (0:ℝ) 1) : EmptySign.CountPoint q w θ s (tilt q w s θ) := by
  have hsa : s < (q.a:ℝ)+1 := by nlinarith only [h.count.2,mul_nonneg hκ q.a_pos.le]
  have hsb : s < (q.b:ℝ)+1 := hsa.trans_le (add_le_add_left (Nat.cast_le.mpr q.a_le_b) 1)
  exact ⟨h.neg,interpolatedCountTilt_nonpos (h.neg 0) hθ hsa hsb,hθ,h.count.1.le,hsa,h.mean.symm⟩

variable {r : ℕ} {q : CaseSequence r} {z : ℕ → Sample r} {κ ε : ℝ}
    {w : ℕ → ℝ → Fin (r+2) → ℝ} {s : ℕ → ℝ → ℝ}

theorem RealPath.referenceSample (h : RealPath q z κ ε w s) (n : ℕ) :
    EmptyReferenceSample (q n) (z n) :=
  ⟨h.degree n,h.reference_tilt n,h.index n⟩

theorem RealPath.weights (h : RealPath q z κ ε w s) (n : ℕ) : (z n).w = ActiveReal.loads (q n) :=
  (h.referenceSample n).loads

def RealPath.reference (h : RealPath q z κ ε w s) (n : ℕ) : ActiveReal.Reference (q n) :=
  (h.referenceSample n).ref

theorem RealPath.comp (h : RealPath q z κ ε w s) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    RealPath (q ∘ φ) (z ∘ φ) κ ε (w ∘ φ) (s ∘ φ) := by
  obtain ⟨p,hp,hcount⟩ := h.count_lower
  exact ⟨h.buffer_pos,h.buffer_le,h.rate_pos,fun n => h.degree (φ n),
    fun n => h.reference_tilt (φ n),fun n => h.index (φ n),hφ.eventually h.point,
    ⟨p,hp,hφ.eventually hcount⟩,hφ.eventually h.stationary⟩

theorem RealPath.regime (h : RealPath q z κ ε w s) (hr : Assembly.RangeData q) : Regime z 0 := by
  refine ⟨tendsto_atTop_mono (fun n => ?_) hr.a_large,Eventually.of_forall (fun n => ?_),
    Eventually.of_forall (fun n => h.index n ▸ ActiveReal.indices_strict (q n))⟩
  · rw [h.weights n]
    exact (hr.normal n).1.le.trans (ActiveReal.loads_bounds (q n) 0).1
  · rw [h.reference_tilt n,neg_zero]

theorem RealPath.cut_le (h : RealPath q z κ ε w s) (n : ℕ) : cutoff (q n) κ ≤ (q n).a := by
  have he : (1-κ)*((q n).a:ℝ) ≤ (q n).a :=
    mul_le_of_le_one_left (q n).a_pos.le (sub_le_self _ h.buffer_pos.le)
  exact Nat.floor_le_of_le (by exact he)

theorem RealPath.row (h : RealPath q z κ ε w s) (n : ℕ) (i : Fin (r+2)) :
    (z n).L i = (q n).rows i.succ+weightStaircase (r+2) i := by
  rw [h.index n]
  rfl

theorem RealPath.eventually_near (h : RealPath q z κ ε w s) (hr : Assembly.RangeData q) :
    ∀ᶠ n in atTop, ∀ θ ∈ Icc (0:ℝ) 1, ∀ i, |w n θ i-(z n).z.v i| ≤ slack (z n).z.v i/2 := by
  have hε := ((tendsto_rpow_neg_atTop h.rate_pos).comp hr.a_large).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [h.point,hε] with n hn he θ hθ i
  have hpos := slack_pos (z n).z.neg i
  have hm := (hn θ hθ).close i
  change |w n θ i-(z n).z.v i| * (slack (z n).z.v i)⁻¹ ≤ _ at hm
  rw [← div_eq_mul_inv,div_le_iff₀ hpos] at hm
  exact hm.trans ((mul_le_mul_of_nonneg_right he.le hpos.le).trans_eq (by ring))

theorem RealPath.eventually_mixedEndpoint (h : RealPath q z κ ε w s) (hr : Assembly.RangeData q) :
    ∀ᶠ n in atTop, EmptyEndpoints.MixedEndpointData (q n) (cutoff (q n) κ)
      (z n).w (z n).z.v (w n) (s n) κ := by
  filter_upwards [h.point,h.eventually_near hr] with n hp hn
  refine ⟨fun i => ?_,fun θ hθ => (hp θ hθ).neg,fun θ hθ i => ?_,
    fun θ hθ => ⟨(hp θ hθ).count.1.le,by
      nlinarith only [(hp θ hθ).count.2,mul_nonneg h.buffer_pos.le (q n).a_pos.le]⟩,
    fun θ hθ => ?_,fun θ hθ => (hp θ hθ).mean⟩
  · simp only [EmptyEndpoints.endpointWeights,← h.row n i,Sample.w,le_add_iff_nonneg_right,zero_le_one]
  · change w n θ i.succ ≤ (z n).z.v i.succ + slack (z n).z.v i.succ/2
    linarith only [(le_abs_self _).trans (hn θ hθ i.succ)]
  · have hf := Nat.lt_floor_add_one ((1-κ)*((q n).a:ℝ))
    change (1-κ)*((q n).a:ℝ) < (cutoff (q n) κ:ℝ)+1 at hf
    nlinarith only [hf,(hp θ hθ).count.2]

end
end Foulkes.FixedScale.Transition.EmptyCurve
