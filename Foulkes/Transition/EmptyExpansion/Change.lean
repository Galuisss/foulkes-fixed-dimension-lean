import Foulkes.Transition.EmptyExpansion.Correction
import Foulkes.Transition.EmptyExpansion.PathCenter
import Foulkes.Transition.EmptyLocal.MixedClusters

namespace Foulkes.FixedScale.Transition.EmptyExpansion
open Filter Topology Finset Real CountCurve
noncomputable section
variable {r k : ℕ}
open Spatial EmptySign EmptyCenter EmptyMoments EmptyTaylor EmptyCurve EmptyLocal
open LargeBox (Phases)
open LargeBox.Saddle (chord norm_chord)
variable {q : CaseSequence r} {z : ℕ → Sample r} {κ e : ℝ}
    {w : ℕ → ℝ → Fin (r+2) → ℝ} {s : ℕ → ℝ → ℝ}
    (hr : Assembly.RangeData q) (he : Assembly.Empty q) (H : RealPath q z κ e w s)
    (θ : ℕ → ℝ) (hθ : ∀ n, θ n ∈ Set.Icc (0:ℝ) 1)

theorem log_horizon (he : Assembly.Empty q) :
    UpperBound (fun n => log (q n).a) (fun n => (q n).hScale) := by
  obtain ⟨c,_,hc,_,_,ht⟩ := he
  exact ⟨c⁻¹,inv_pos.mpr hc,ht.mono fun _ h => (le_inv_mul_iff₀ hc).mpr h.1⟩

include hr H hθ in
theorem near : ReferenceNear z (fun n => w n (θ n)) := by
  intro α ha
  filter_upwards [H.point,((tendsto_rpow_neg_atTop H.rate_pos).comp hr.a_large).eventually_le_const ha]
    with n hn ht i
  have he := (hn _ (hθ n)).close i
  have hh := he.trans ht
  change _ * (slack (z n).z.v i)⁻¹ ≤ α at hh
  rwa [← div_eq_mul_inv,div_le_iff₀ (slack_pos (z n).z.neg i)] at hh

include hr H hθ in
theorem insertion_lower :
    ∃ L > (0:ℝ), ∀ᶠ n in atTop, 0 < omega (q n) (w n (θ n) 0) (s n (θ n)) ∧
      L*omega (q n) (w n (θ n) 0) (s n (θ n)) ≤ actualInsertion (q n) (w n (θ n)) (s n (θ n)) (θ n) := by
  let ν n := w n (θ n)
  let b n := s n (θ n)
  let ξ n := tilt (q n) (ν n) (b n) (θ n)
  have hp : ∀ᶠ n in atTop, PathPoint (q n) (z n) κ e (θ n) (ν n) (b n) :=
    H.point.mono fun n ht => ht _ (hθ n)
  have he := (tendsto_rpow_neg_atTop H.rate_pos).comp hr.a_large
  have hclose : ∀ᶠ n in atTop, ∀ i,
      |ν n i-(H.reference n).v i| * width (H.reference n).v i ≤ 1/4 := by
    filter_upwards [hp,he.eventually_le_const (by norm_num : (0:ℝ)<1/4)] with n hp he i
    exact (hp.close i).trans he
  have hξ : Tendsto ξ atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a:=fun n => 4*(((q n).a:ℝ)^(-e))^2)
      (hp.mono fun n ht => ?_) ?_
    · rw [Real.norm_eq_abs]
      exact ht.small_tilt
    simpa using (he.pow 2).const_mul 4
  obtain ⟨p,hp',hl⟩ := H.count_lower
  obtain ⟨L,_,P,hL,_,_,hh⟩ := eventually_reference_insertion_compare_omega q
    H.reference ν θ b ξ hp' (mul_pos (by norm_num : (0:ℝ)<2) H.buffer_pos)
    hr.large hr.normal hr.small hr.colors hr.scale hr.horizon hξ
    (Eventually.of_forall fun n => (hr.normal n).2.2.1)
    (hp.mono fun n ht => ht.countPoint H.buffer_pos.le (hθ n)) hclose
    ((hl.and hp).mono fun n ht => ⟨ht.1 _ (hθ n),ht.2.count.2.le⟩)
  exact ⟨L,hL,hh.mono fun n ht => ⟨(rpow_pos_of_pos (q n).a_pos _).trans_le ht.2.2,ht.1⟩⟩

/-- A single inverse-logarithmic disk carries every fixed count order.
The smaller power disk pays for division at the Weyl walls. -/
def DiskSaving (x : Sample r) (q : Configuration r) (ν : Fin (r+2) → ℝ) (s t κ c ε τ : ℝ)
    (k : ℕ) :=
  ∃ C : EmptyComplex.Center q.a q.b t x.z.v ν (c/(log q.a)^2) s (1*q.aScale)
    (EmptyComplex.tiltBound ν (κ*(q.a:ℝ))),
    ∀ p ∈ EmptyComplex.actualDisk x.z.v ν ((q.a:ℝ)^(-τ)), ∀ V : Phases r, ‖V‖ ≤ (q.a:ℝ)^τ →
      ‖change x q t (C.s p) (C.xi p) p V k /
        (actualInsertion q ν s t:ℂ)‖ ≤ (q.a:ℝ)^(-ε)

private theorem point_saving {x : Sample r} {q : Configuration r}
    {ν : Fin (r+2) → ℝ} {s t κ c ε τ D F M B L : ℝ}
    (C : EmptyComplex.Center q.a q.b t x.z.v ν (c/(log q.a)^2) s (1*q.aScale)
      (EmptyComplex.tiltBound ν (κ*(q.a:ℝ)))) (k : ℕ)
    (hε : 0 < ε) (hD : 0 < D) (hF : 0 < F) (hM : 0 < M)
    (hL : 0 < L) (hl : 1 ≤ log q.a)
    (hΩ : 0 < omega q (ν 0) s) (ho : L*omega q (ν 0) s ≤ actualInsertion q ν s t)
    (ht : EmptyComplex.tiltBound ν (κ*(q.a:ℝ)) ≤ referenceCountGap x.z.v/4)
    (hp : EmptyComplex.actualDisk x.z.v ν ((q.a:ℝ)^(-τ)) ⊆
      EmptyComplex.actualDisk x.z.v ν (c/(log q.a)^2))
    (hk : momentCost k M D F*log q.a*(q.a:ℝ)^(-(2*ε))+B*(q.a:ℝ)^(-3/8:ℝ) ≤
      (q.a:ℝ)^(-ε)*L)
    (hw : ∀ p ∈ EmptyComplex.actualDisk x.z.v ν ((q.a:ℝ)^(-τ)),
      ∀ V : Phases r, ‖V‖ ≤ ((q.a:ℝ)^τ) →
      LocalCountWindow q x t p (C.s p) (C.xi p) V ε (omega q (ν 0) s) D F M)
    (hi : ∀ V : Phases r, ‖V‖ ≤ ((q.a:ℝ)^τ) →
      ∀ p ∈ EmptyComplex.actualDisk x.z.v ν ((q.a:ℝ)^(-τ)),
      ∀ y ξ : ℂ, ‖y-(s:ℂ)‖ ≤ 1*q.aScale → ξ.re ≤ 1 →
      ‖complexInsertion q.a q.b (move p (x.phi false V)) y ξ -
        complexInsertion q.a q.b p y ξ‖ ≤ B*(q.a:ℝ)^(-3/8:ℝ)*omega q (ν 0) s) :
    DiskSaving x q ν s t κ c ε τ k := by
  refine ⟨C,fun p hp' V hV => ?_⟩
  have hs := C.s_mem p (hp hp')
  rw [Metric.mem_ball,dist_eq_norm] at hs
  have hξ : (C.xi p).re ≤ 1 := by
    have hh := C.xi_bound p (hp hp')
    exact ((Complex.re_le_norm _).trans hh).trans (ht.trans
      (by unfold referenceCountGap;linarith only [exp_pos (x.z.v (Fin.succ 0))]))
  have hh := hi V hV p hp' (C.s p) (C.xi p) hs.le hξ
  have ha := change_le k (hw p hp' V hV) hε hΩ.le hD.le hF.le hM.le hl hh
  have ho' := (mul_pos hL hΩ).trans_le ho
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ho',div_le_iff₀ ho']
  refine ha.trans ((mul_le_mul_of_nonneg_right hk hΩ.le).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ho (rpow_nonneg q.a_pos.le _)

theorem reference_angle (n : ℕ) (V : Phases r) :
    referenceAngle (H.reference n) V = (z n).phi false V := by
  funext i
  simp only [referenceAngle,Sample.phi,Saddle.angle,Saddle.scale_eval,Saddle.sizes,
    Fin.cons_succ,Saddle.lengths,Saddle.mass,← H.weights n]
  rfl

include hr he H hθ in
theorem disk_saving :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ε ≤ 1/64 ∧ ∀ τ ∈ Set.Ioc (0:ℝ) ε, ∀ k : ℕ, ∀ᶠ n in atTop,
      DiskSaving (z n) (q n) (w n (θ n)) (s n (θ n)) (θ n) κ c ε τ k := by
  obtain ⟨c,hc,b,hb,hwin⟩ := eventually_center_localCountWindow q z hr (log_horizon he)
    H θ (Eventually.of_forall hθ) (K:=1) zero_lt_one
  let ε := min b (1/64)
  have hε : 0 < ε := lt_min hb (by norm_num)
  have he' : ε ≤ 1/64 := min_le_right _ _
  refine ⟨c,ε,hc,hε,he',fun τ hτ k => ?_⟩
  obtain ⟨D,F,M,hD,hF,hM,hd⟩ := hwin ε ⟨hε,min_le_left _ _⟩ τ hτ
  have hClose : ∀ᶠ n in atTop, ∀ i, |w n (θ n) i-(H.reference n).v i| ≤
      slack (H.reference n).v i/4 := by
    filter_upwards [near hr H θ hθ (1/4) (by norm_num)] with n hn i
    exact (hn i).trans_eq (by change _ = slack (z n).z.v i/4;ring)
  have hCount : ∀ᶠ n in atTop, 0 ≤ s n (θ n) ∧
      s n (θ n) ≤ (1-2*κ)*(q n).a :=
    H.point.mono fun n ht => ⟨(ht _ (hθ n)).count.1.le,(ht _ (hθ n)).count.2.le⟩
  obtain ⟨B,_,hi⟩ := eventually_insertion_phase_of_transition q H.reference
    (fun n => w n (θ n)) (fun n => s n (θ n)) hτ.1 (hτ.2.trans he')
    (mul_pos (by norm_num : (0:ℝ)<2) H.buffer_pos) (κ:=1) zero_le_one
    hr.large hr.normal hr.small hr.colors hr.scale hr.horizon hClose hCount
  obtain ⟨L,hL,hl⟩ := insertion_lower hr H θ hθ
  have hk := rate_small hr.a_large hε (he'.trans (by norm_num)) hL (momentCost k M D F) B
  have hp := EmptyComplex.eventually_powerDisk_subset_logDisk hr.a_large
    (fun n => (z n).z.v) w (fun n => (z n).z.neg) hc hτ.1
  obtain ⟨_,_,htilt⟩ := eventually_center_of_realPath q z hr (log_horizon he) H (K:=1) zero_lt_one
  filter_upwards [hd,hi,hl,hk,hp,htilt,(tendsto_log_atTop.comp hr.a_large).eventually_ge_atTop 1]
    with n hd hi hl hk hp htilt hlog
  obtain ⟨C,hc'⟩ := hd
  simp only [reference_angle H] at hi
  exact point_saving (x:=z n) (q:=q n) (ε:=ε) (τ:=τ) (κ:=κ) C k hε hD hF hM hL hlog hl.1 hl.2 (htilt (θ n) (hθ n)).1
    (hp (θ n)) hk hc' hi

end
end Foulkes.FixedScale.Transition.EmptyExpansion
