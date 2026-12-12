import Foulkes.Transition.EmptyEndpoints.Sequence
import Foulkes.Transition.EmptyCountCertificate

namespace Foulkes.FixedScale.Transition.EmptyEndpoints

open Finset Filter Topology Real Set Spatial

noncomputable section

/-- The two endpoint problems use the same shift and truncation as the
mixed curve, with the real center separated from the omitted counts. -/
structure MixedEndpointData {r : ℕ} (q : Configuration r) (J : ℕ)
    (W ref : Fin (r+2) → ℝ) (w : ℝ → Fin (r+2) → ℝ) (s : ℝ → ℝ) (κ : ℝ) : Prop where
  shift : ∀ i, endpointWeights q i ≤ W i
  neg : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i, w t i < 0
  close : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i : Fin (r+1), w t i.succ ≤ inflate ref i.succ
  count : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ s t ∧ s t ≤ q.a
  margin : ∀ t ∈ Set.Icc (0:ℝ) 1, κ*q.a ≤ (J:ℝ)+1-s t
  stationary : ∀ t ∈ Set.Icc (0:ℝ) 1, interpolatedCountMean q.a q.b (fun i ↦ exp (w t i)) t
    (interpolatedCountTilt q.a q.b (w t 0) t (s t)) = s t

private theorem counts_le_two_square {r : ℕ} (q : Configuration r) (h : q.Normal) (hq : q.Legal) :
    (q.a:ℝ) ≤ 2*(q.a:ℝ)^2 ∧ (q.b:ℝ) ≤ 2*(q.a:ℝ)^2 := by
  have ha : 1 ≤ q.a := (by decide : 1 ≤ 2).trans q.a_ge_two
  have hb : q.b ≤ q.a + q.tail := by
    have := h.2.2.2
    omega
  have htail : q.tail ≤ q.tailSize := by
    rw [Configuration.tailSize,Fin.sum_univ_succ,Configuration.tail]
    exact Nat.le_add_left _ _
  have hSize : q.tailSize ≤ q.a^2 := (Nat.le_add_right _ _).trans hq
  have hA : q.a ≤ q.a^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  constructor
  · exact_mod_cast (show q.a ≤ 2*q.a^2 by omega)
  · exact_mod_cast (show q.b ≤ 2*q.a^2 by omega)

/-- The endpoints of the actual count interpolation have arbitrary
negative-power remainder relative to the common Legendre exponent. -/
theorem endpoint_remainders_le_power {r : ℕ} (q : CaseSequence r) (J : ℕ → ℕ)
    (W ref : ℕ → Fin (r+2) → ℝ) (w : ℕ → ℝ → Fin (r+2) → ℝ) (s : ℕ → ℝ → ℝ)
    (ha : Tendsto (fun t ↦ (q t).a) atTop atTop) (hn : ∀ t, (q t).Normal)
    (hLegal : ∀ᶠ t in atTop, (q t).Legal)
    (hR : UpperBound (fun t ↦ (q t).scale) (fun t ↦ (q t).a))
    (hH : UpperBound (fun t ↦ (q t).hScale) (fun t ↦ log (q t).a))
    {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ)
    (hRef : ∀ᶠ t in atTop, (∀ i, ref t i < 0) ∧ volume (ref t) ≤ C*(q t).scale ∧
      (q t).m ≤ 2*(width (ref t) 0-1)*volume (ref t))
    (hMixed : ∀ᶠ t in atTop, MixedEndpointData (q t) (J t) (W t) (ref t) (w t) (s t) κ)
    (N : ℝ) :
    ∀ᶠ t in atTop,
      |CountCurve.remainder (q t) (q t).b (q t).a (J t)| ≤
        exp (action (q t) (W t) (w t 0) (s t 0) 0)*((q t).a:ℝ)^(-N) ∧
      |CountCurve.remainder (q t) (q t).a (q t).b (J t)| ≤
        exp (action (q t) (W t) (w t 1) (s t 1) 1)*((q t).a:ℝ)^(-N) := by
  have hPole := eventually_pole_lower_of_reference q ref ha hn hR hH hC hRef
  have hCounts := hLegal.mono fun t hq ↦ counts_le_two_square (q t) (hn t) hq
  have hPoly0 : ∀ᶠ t in atTop, (q t).a ≤ (q t).b ∧ ((q t).b:ℝ) ≤ 2*((q t).a:ℝ)^2 :=
    hCounts.mono fun t h ↦ ⟨(q t).a_le_b,h.2⟩
  have hPoly1 : ∀ᶠ t in atTop, (q t).a ≤ (q t).a ∧ ((q t).a:ℝ) ≤ 2*((q t).a:ℝ)^2 :=
    hCounts.mono fun _ h ↦ ⟨le_rfl,h.1⟩
  have h₀ : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hGeom0 := hMixed.mono fun t hm ↦
    show (∀ i, w t 0 i < 0) ∧ 0 ≤ s t 0 ∧ s t 0 ≤ (q t).a ∧
      (∀ i, endpointWeights (q t) i ≤ W t i) ∧ κ*(q t).a ≤ (J t:ℝ)+1-s t 0 ∧
      positiveCountMean (q t).a (fun i ↦ exp (w t 0 i)) (axisCountDeriv (w t 0 0) (q t).a (q t).b (s t 0)) = s t 0 from ⟨hm.neg 0 h₀,(hm.count 0 h₀).1,(hm.count 0 h₀).2,hm.shift,hm.margin 0 h₀,
    (show positiveCountMean (q t).a (fun i ↦ exp (w t 0 i)) (axisCountDeriv (w t 0 0) (q t).a (q t).b (s t 0)) = s t 0
      from by simpa only [interpolatedCountMean,interpolatedCountTilt,sub_zero,one_mul,zero_mul,add_zero]
        using hm.stationary 0 h₀)⟩
  have hGeom1 := hMixed.mono fun t hm ↦
    show (∀ i, w t 1 i < 0) ∧ 0 ≤ s t 1 ∧ s t 1 ≤ (q t).a ∧
      (∀ i, endpointWeights (q t) i ≤ W t i) ∧ κ*(q t).a ≤ (J t:ℝ)+1-s t 1 ∧
      positiveCountMean (q t).b (fun i ↦ exp (w t 1 i)) (axisCountDeriv (w t 1 0) (q t).b (q t).a (s t 1)) = s t 1 from ⟨hm.neg 1 h₁,(hm.count 1 h₁).1,(hm.count 1 h₁).2,hm.shift,hm.margin 1 h₁,
    (show positiveCountMean (q t).b (fun i ↦ exp (w t 1 i)) (axisCountDeriv (w t 1 0) (q t).b (q t).a (s t 1)) = s t 1
      from by simpa only [interpolatedCountMean,interpolatedCountTilt,sub_self,one_mul,zero_mul,zero_add]
        using hm.stationary 1 h₁)⟩
  have hPole0 := (hMixed.and hPole).mono fun t h i ↦ h.2 (w t 0) (h.1.neg 0 h₀) i (h.1.close 0 h₀ i)
  have hPole1 := (hMixed.and hPole).mono fun t h i ↦ h.2 (w t 1) (h.1.neg 1 h₁) i (h.1.close 1 h₁ i)
  have hl := remainder_le_power_eventually q (fun t ↦ (q t).b) (fun t ↦ (q t).a) J W (fun t ↦ w t 0)
    (fun t ↦ s t 0) ha (by norm_num : (0:ℝ) < 2) hκ hPoly0 hGeom0 hPole0 N
  have hr := remainder_le_power_eventually q (fun t ↦ (q t).a) (fun t ↦ (q t).b) J W (fun t ↦ w t 1)
    (fun t ↦ s t 1) ha (by norm_num : (0:ℝ) < 2) hκ hPoly1 hGeom1 hPole1 N
  simpa only [action_zero,action_one] using hl.and hr

/-- An inverse-power lower bound on the positive insertion scale converts
the endpoint estimates to the exact constants in `EmptyCount`. -/
theorem endpoint_remainders_for_certificate {r : ℕ} (q : CaseSequence r) (J : ℕ → ℕ)
    (W ref : ℕ → Fin (r+2) → ℝ) (w : ℕ → ℝ → Fin (r+2) → ℝ) (s : ℕ → ℝ → ℝ)
    (ha : Tendsto (fun t ↦ (q t).a) atTop atTop) (hn : ∀ t, (q t).Normal)
    (hLegal : ∀ᶠ t in atTop, (q t).Legal)
    (hR : UpperBound (fun t ↦ (q t).scale) (fun t ↦ (q t).a))
    (hH : UpperBound (fun t ↦ (q t).hScale) (fun t ↦ log (q t).a))
    {C κ : ℝ} (hC : 0 < C) (hκ : 0 < κ)
    (hRef : ∀ᶠ t in atTop, (∀ i, ref t i < 0) ∧ volume (ref t) ≤ C*(q t).scale ∧
      (q t).m ≤ 2*(width (ref t) 0-1)*volume (ref t))
    (hMixed : ∀ᶠ t in atTop, MixedEndpointData (q t) (J t) (W t) (ref t) (w t) (s t) κ)
    (δ : ℕ → ℝ) {E : ℝ} (hδ : ∀ᶠ t in atTop, ((q t).a:ℝ)^(-E) ≤ δ t) :
    ∀ᶠ t in atTop,
      |CountCurve.remainder (q t) (q t).b (q t).a (J t)| ≤
        (δ t)^2/8*exp (action (q t) (W t) (w t 0) (s t 0) 0) ∧
      |CountCurve.remainder (q t) (q t).a (q t).b (J t)| ≤
        (δ t)^2/8*exp (action (q t) (W t) (w t 1) (s t 1) 1) := by
  filter_upwards [hδ,endpoint_remainders_le_power q J W ref w s ha hn hLegal hR hH hC hκ hRef hMixed (2*E+3)]
    with t ht hRem
  let a : ℝ := (q t).a
  have ha₀ : 0 < a := (q t).a_pos
  have ha₂ : (2:ℝ) ≤ a := by change (2:ℝ) ≤ (q t).a; exact_mod_cast (q t).a_ge_two
  have hSq := pow_le_pow_left₀ (rpow_nonneg ha₀.le _) ht 2
  have hPow : a^(-(2*E+3)) ≤ (δ t)^2/8 := by
    rw [show -(2*E+3) = (-E)*2 + -3 by ring,rpow_add ha₀,rpow_mul ha₀.le,rpow_ofNat]
    have hA : a^(-3:ℝ) ≤ 1/8 := by
      rw [rpow_neg ha₀.le,rpow_ofNat,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) ha₂ 3])
    exact (mul_le_mul hSq hA (rpow_nonneg ha₀.le _) (sq_nonneg _)).trans_eq (by ring)
  constructor
  · exact hRem.1.trans ((mul_le_mul_of_nonneg_left hPow (exp_pos _).le).trans_eq (mul_comm _ _))
  · exact hRem.2.trans ((mul_le_mul_of_nonneg_left hPow (exp_pos _).le).trans_eq (mul_comm _ _))

end
end Foulkes.FixedScale.Transition.EmptyEndpoints
