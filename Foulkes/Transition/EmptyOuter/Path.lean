import Foulkes.Transition.EmptyOuter.Sequence
import Foulkes.Transition.EmptyOuter.Central
import Foulkes.Transition.EmptyCurve.Bounds

namespace Foulkes.FixedScale.Transition.EmptyCurve

open Real Filter Topology MeasureTheory Set Spatial Spatial.Sample EmptyLocal EmptyOuter
open LargeBox (Phases)
noncomputable section

variable {r : ℕ} {q : CaseSequence r} {z : ℕ → Sample r} {κ ε : ℝ}
    {w : ℕ → ℝ → Fin (r+2) → ℝ} {s : ℕ → ℝ → ℝ}

private def leadingPower (r : ℕ) : ℝ :=
  2*(((3*r+15)*(r+2)*(r+2)+(r+2):ℕ):ℝ)

private theorem leadingPower_nonneg (r : ℕ) : 0 ≤ leadingPower r := by
  unfold leadingPower
  positivity

private theorem eventually_leading (h : RealPath q z κ ε w s) (hr : Assembly.RangeData q) :
    ∀ᶠ n in atTop, ∀ θ ∈ Icc (0:ℝ) 1,
      (∀ i, w n θ i < 0) ∧ StrictAnti (w n θ) ∧
        ((q n).a:ℝ)^(-leadingPower r) ≤ leadingAt (w n θ) := by
  have hHead := EmptyOrder.eventually_reference_head_separated q hr.large hr.normal hr.small
    hr.colors hr.scale hr.horizon
  have hBase := EmptyOrder.eventually_weyl_base_le_a_sq q hr.large hr.normal hr.scale hr.horizon
  filter_upwards [h.point,h.eventually_near hr,hHead,hBase] with n hn hnear hhead hbase θ hθ
  have hp := hn θ hθ
  have hs := hhead (z n) (h.degree n) (h.reference_tilt n) (h.index n)
  have ho := EmptyOrder.real_order_gap (q n) (z n) (h.degree n)
    (h.index n ▸ ActiveReal.indices_strict (q n)) (w n θ) (hnear θ hθ) hs hθ
    (hp.countPoint h.buffer_pos.le hθ).tilt hp.loads
  exact ⟨ho.1,ho.2.1,leadingAt_power_lower (q n) (w n θ) hbase ho.2.2.2 ho.2.2.1⟩

theorem RealPath.eventually_ordered (h : RealPath q z κ ε w s) (hr : Assembly.RangeData q) :
    ∀ᶠ n in atTop, ∀ θ ∈ Icc (0:ℝ) 1, (∀ i, w n θ i < 0) ∧ StrictAnti (w n θ) :=
  (eventually_leading h hr).mono fun _ hn θ hθ => ⟨(hn θ hθ).1,(hn θ hθ).2.1⟩

theorem RealPath.eventually_strictAnti (h : RealPath q z κ ε w s) (hr : Assembly.RangeData q)
    (θ : ℕ → ℝ) (hθ : ∀ n, θ n ∈ Icc (0:ℝ) 1) :
    ∀ᶠ n in atTop, StrictAnti (w n (θ n)) :=
  (h.eventually_ordered hr).mono fun n hn => (hn (θ n) (hθ n)).2

private def atCutoff {q : Configuration r} {z : Sample r} {κ ε θ : ℝ}
    {w : Fin (r+2) → ℝ} {s : ℝ} (h : PathPoint q z κ ε θ w s)
    (ha : 1 ≤ κ*(q.a:ℝ)) :
    EmptyCountStationary q θ (cutoff q κ:ℝ) z.w := by
  refine ⟨w,s,h.neg,⟨h.count.1,?_⟩,h.mean.symm,h.loads⟩
  have hf := Nat.lt_floor_add_one ((1-κ)*(q.a:ℝ))
  change (1-κ)*(q.a:ℝ) < (cutoff q κ:ℝ)+1 at hf
  linarith only [hf,h.count.2,ha]

private theorem chart_of_near (x : Sample r) (ν : Fin (r+2) → ℝ)
    (h : ∀ i, |ν i-x.z.v i| ≤ slack x.z.v i/2) :
    ∃ c : Fin (r+2) → ℝ, (∀ i, |c i| ≤ 1/2) ∧ ν = referenceChart x.z.v c := by
  let c (i : Fin (r+2)) := (ν i-x.z.v i)/slack x.z.v i
  refine ⟨c,fun i => ?_,?_⟩
  · have hp := slack_pos x.z.neg i
    unfold c
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (h i).trans_eq (by ring)
  · funext i
    change ν i = x.z.v i+slack x.z.v i*c i
    unfold c
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ (slack_pos x.z.neg i).ne']
    ring

/-- The outer part of the actual derivative integral along the real
stationary path tends to zero at every positive power cutoff. -/
theorem RealPath.integral_outer_tendsto_zero (h : RealPath q z κ ε w s) (hr : Assembly.RangeData q)
    (θ : ℕ → ℝ) (hθ : ∀ n, θ n ∈ Icc (0:ℝ) 1) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n => ∫ V,
      actualKernelAt (z n) (w n (θ n)) (q n) (cutoff (q n) κ) (θ n)
        (EmptyEndpoints.action (q n) (z n).w (w n (θ n)) (s n (θ n)) (θ n))
        (actualInsertion (q n) (w n (θ n)) (s n (θ n)) (θ n)) V -
      (centralDomain (z n) (cluster z true) (((q n).a:ℝ)^η)).indicator
        (actualKernelAt (z n) (w n (θ n)) (q n) (cutoff (q n) κ) (θ n)
          (EmptyEndpoints.action (q n) (z n).w (w n (θ n)) (s n (θ n)) (θ n))
          (actualInsertion (q n) (w n (θ n)) (s n (θ n)) (θ n))) V) atTop (𝓝 0) := by
  obtain ⟨K,hK,hk⟩ := hr.colors
  obtain ⟨C,hC,hGeom⟩ := ActiveReal.saddle_geometry r 0 hK
  obtain ⟨DI,hI⟩ := h.eventually_insertion_polynomial hr
  let D := max DI (leadingPower r)
  let c := exp (-1/2)*(1/C)
  have hc : 0 < c := mul_pos (exp_pos _) (one_div_pos.mpr hC)
  let J (n : ℕ) := cutoff (q n) κ
  have hRef := h.regime hr
  have hBase := EmptyOrder.eventually_weyl_base_le_a_sq q hr.large hr.normal hr.scale hr.horizon
  have hData : ∀ᶠ n in atTop, (z n).d ≤ (q n).a ∧ J n ≤ (q n).a ∧
      ((q n).b:ℝ)+1 ≤ ((q n).a:ℝ)^2 ∧ c ≤ exp (-1/2)*exp ((z n).z.v 1) := by
    filter_upwards [hk,hRef.regular,hBase] with n hk hw hb
    have hHead : 2^(r+3) < ActiveReal.loads (q n) 0 := h.weights n ▸ hw.1
    have hh := hGeom (q n) (h.reference n) (hr.normal n) hk hHead (by norm_num)
    refine ⟨(h.degree n).le,h.cut_le n,?_,mul_le_mul_of_nonneg_left hh.2.2.2.2.2 (exp_pos _).le⟩
    linarith only [hb,Nat.cast_nonneg (α:=ℝ) (q n).b]
  have hE := eventually_actualKernelAt_outer_le q z J hr.large (D:=D) (T:=1)
    hRef hc hη hData 1
  have hlim := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1)).comp hr.a_large
  refine squeeze_zero_norm' ?_ hlim
  have hε := (tendsto_rpow_neg_atTop h.rate_pos).comp hr.a_large
  have hκ := hr.a_large.eventually_ge_atTop (1/κ)
  filter_upwards [hE,hI,eventually_leading h hr,h.point,h.eventually_near hr,hκ,
    hε.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n hE hI hL hpt hNear hk hSmall
  have ha : (1:ℝ) ≤ (q n).a := by exact_mod_cast (show 1 ≤ (q n).a by have := (q n).a_ge_two; omega)
  have hp := hpt (θ n) (hθ n)
  have hk' : 1 ≤ κ*((q n).a:ℝ) := by
    have hh := (div_le_iff₀ h.buffer_pos).mp hk
    exact hh.trans_eq (mul_comm _ _)
  let p := atCutoff hp hk'
  have hT : -1 ≤ p.xi := by
    have he := pow_le_pow_left₀ (rpow_nonneg (q n).a_pos.le _) hSmall.le 2
    have hh := hp.small_tilt
    change |p.xi| ≤ 4*(((q n).a:ℝ)^(-ε))^2 at hh
    linarith only [neg_abs_le p.xi,hh,he]
  obtain ⟨v,hv,hv'⟩ := chart_of_near (z n) (w n (θ n)) (hNear (θ n) (hθ n))
  have hD₁ := rpow_le_rpow_of_exponent_le ha (neg_le_neg (le_max_left DI (leadingPower r)))
  have hD₂ := rpow_le_rpow_of_exponent_le ha (neg_le_neg (le_max_right DI (leadingPower r)))
  exact hE (θ n) (hθ n) p v hv hv' hT
    (hD₂.trans (hL (θ n) (hθ n)).2.2) _ (hD₁.trans (hI (θ n) (hθ n)))

private theorem eventually_reference_weight_bound (h : RealPath q z κ ε w s) (hr : Assembly.RangeData q) :
    ∀ᶠ n in atTop, ∀ i, (z n).w i ≤ ((q n).a:ℝ)^2 := by
  filter_upwards [hr.small.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    hr.a_large.eventually_ge_atTop (2*(r+2:ℝ))] with n hs hn i
  have hL : StrictAnti (z n).L := h.index n ▸ ActiveReal.indices_strict (q n)
  have hi : (z n).w i ≤ (z n).w 0 := by
    have hh : ((z n).L i:ℝ) ≤ (z n).L 0 := Nat.cast_le.mpr (hL.antitone (Fin.zero_le i))
    exact add_le_add_left hh 1
  refine hi.trans ?_
  rw [h.weights n,ActiveReal.loads_head]
  have h₁ := (div_le_iff₀ (sq_pos_of_pos (q n).a_pos)).mp hs.le
  have ha : (1:ℝ) ≤ (q n).a := by exact_mod_cast (show 1 ≤ (q n).a by have := (q n).a_ge_two; omega)
  have h₂ := mul_le_mul_of_nonneg_right ha (q n).a_pos.le
  nlinarith only [h₁,h₂,hn]

private theorem primary_indicator (x : Sample r) (ν : Fin (r+2) → ℝ)
    (U : Set (Phases r)) (A : Phases r → ℂ) :
    U.indicator (fullPrimaryKernelAt x ν A) = fullPrimaryKernelAt x ν (U.indicator A) := by
  funext V
  by_cases hu : V ∈ U <;> by_cases hx : V ∈ x.inversionDomain false <;>
    simp [fullPrimaryKernelAt,hu,hx]

/-- A single Taylor order works for all primary and correction amplitudes
on the stationary path, with the central truncation in the primary input. -/
theorem RealPath.integral_central_tendsto_zero (h : RealPath q z κ ε w s) (hr : Assembly.RangeData q)
    (θ : ℕ → ℝ) (hθ : ∀ n, θ n ∈ Icc (0:ℝ) 1) (η : ℝ) :
    ∃ N : ℝ, ∀ (A F₀ : ℕ → Phases r → ℂ) (F : ℕ → ChamberAmplitude r),
      (∀ᶠ n in atTop, ∀ V ∈ (z n).inversionDomain false ∩
          centralDomain (z n) (cluster z true) (((q n).a:ℝ)^η),
        F n V (base (w n (θ n))) = F₀ n V*EmptyLocal.padding (V 0) ∧
          ‖actualAmplitudeAt (z n) (w n (θ n)) (q n) (cutoff (q n) κ) (θ n)
            (EmptyEndpoints.action (q n) (z n).w (w n (θ n)) (s n (θ n)) (θ n))
            (actualInsertion (q n) (w n (θ n)) (s n (θ n)) (θ n)) V - A n V - F₀ n V‖ ≤
              ((q n).a:ℝ)^(-N)) →
      Tendsto (fun n => ∫ V,
        (centralDomain (z n) (cluster z true) (((q n).a:ℝ)^η)).indicator
          (actualKernelAt (z n) (w n (θ n)) (q n) (cutoff (q n) κ) (θ n)
            (EmptyEndpoints.action (q n) (z n).w (w n (θ n)) (s n (θ n)) (θ n))
            (actualInsertion (q n) (w n (θ n)) (s n (θ n)) (θ n))) V -
        fullPrimaryKernelAt (z n) (w n (θ n))
          ((centralDomain (z n) (cluster z true) (((q n).a:ℝ)^η)).indicator (A n)) V -
        taylorCorrection (z n) (w n (θ n)) (cluster z true) (((q n).a:ℝ)^η) (F n) V) atTop (𝓝 0) := by
  let N := ((3*(r+2):ℕ):ℝ)+2*leadingPower r+1
  refine ⟨N,?_⟩
  intro A F₀ F hErr
  simp_rw [← primary_indicator]
  apply integral_central_error_tendsto_zero z (fun n => w n (θ n)) q _ θ _ _ _
    (cluster z true) A F₀ F (D:=leadingPower r) (lt_add_one _) hr.a_large
  have hBase := EmptyOrder.eventually_weyl_base_le_a_sq q hr.large hr.normal hr.scale hr.horizon
  filter_upwards [eventually_leading h hr,hBase,eventually_reference_weight_bound h hr,hErr] with n hL hbase hw he
  have ho := hL (θ n) (hθ n)
  have hd : ((z n).d:ℝ)+1 ≤ ((q n).a:ℝ)^2 := by
    rw [h.degree n]
    have hab : ((q n).a:ℝ) ≤ (q n).b := Nat.cast_le.mpr (q n).a_le_b
    linarith only [hab,hbase,(q n).a_pos]
  have ha : (1:ℝ) ≤ (q n).a := by exact_mod_cast (show 1 ≤ (q n).a by have := (q n).a_ge_two; omega)
  exact ⟨ho.1,hd,hw,rpow_le_one_of_one_le_of_nonpos ha (neg_nonpos.mpr (leadingPower_nonneg r)),ho.2.2,he⟩

end
end Foulkes.FixedScale.Transition.EmptyCurve
