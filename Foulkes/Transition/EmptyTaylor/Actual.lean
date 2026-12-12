import Foulkes.Transition.EmptyTaylor.Powers
import Foulkes.Transition.EmptyTaylor.Taylor
import Foulkes.Transition.EmptyComplex.Disk

namespace Foulkes.FixedScale.Transition.EmptyTaylor

open Filter Topology Real Spatial
noncomputable section

variable {r : ℕ}

theorem axisPressure_second_derivative_bound (x : Configuration r) {p s : ℂ}
    (hp : p.re < 0) {t R : ℝ} (ht : t ∈ Set.Icc 0 1) (hR : 0 < R)
    (hsmall : atomBound p s x.a R ≤ 1/2) :
    ‖iteratedDeriv 2 (fun u => axisPressure x p (s+u) t) 0‖ ≤
      3*atomBound p s x.a R/((1-exp p.re)*R^2) := by
  obtain ⟨hF,hb⟩ := mixedNumerator_disk_bound x hp ht hsmall
  let c := axisPressure x p s t-mixedNumerator x p s t 0
  have he : (fun u => axisPressure x p (s+u) t) = fun u => c+mixedNumerator x p s t u := by
    funext u
    unfold c
    linear_combination axisPressure_sub x p s t u
  rw [he,iteratedDeriv_const_add (by decide : 0 < (2:ℕ))]
  have h := norm_countCoeff_le hR hF (fun u hu => hb u (Metric.sphere_subset_closedBall hu)) 2
  norm_num [norm_mul,pow_two] at h ⊢
  have hx := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
  calc
    _ = 2*(1/2*‖iteratedDeriv 2 (mixedNumerator x p s t) 0‖) := by ring
    _ ≤ _ := hx.trans_eq (by rw [div_div];ring)

theorem head_close_of_actualDisk (x : Configuration r) (ref : Sample r) (ν : Fin (r+2) → ℝ)
    {C ε : ℝ} {p : Fin (r+2) → ℂ} (hA : 0 < x.aScale)
    (hWidth : x.aScale ≤ C*width ref.z.v 0)
    (hp : p ∈ EmptyComplex.actualDisk ref.z.v ν ((x.a:ℝ)^(-ε))) :
    ‖p 0-(ν 0:ℂ)‖ ≤ C*((x.a:ℝ)^(-ε))/x.aScale := by
  have hs := hp 0
  have hδ : 0 < 1-exp (ref.z.v 0) := Spatial.slack_pos ref.z.neg 0
  change x.aScale ≤ C*(1-exp (ref.z.v 0))⁻¹ at hWidth
  change ‖p 0-(ν 0:ℂ)‖ < (x.a:ℝ)^(-ε)*(1-exp (ref.z.v 0)) at hs
  have h := mul_le_mul_of_nonneg_right hWidth hδ.le
  rw [mul_assoc,inv_mul_cancel₀ hδ.ne',mul_one] at h
  exact hs.le.trans ((mul_le_mul_of_nonneg_left ((le_div_iff₀ hA).mpr (by
    simpa only [mul_comm] using h)) (rpow_nonneg x.a_pos.le _)).trans_eq (by ring))

/-- Taylor coefficients and truncations at the actual complex centers,
on the power-sized subdisc of the spatial continuation. -/
theorem eventually_actualTaylor (q : CaseSequence r) (ref : ℕ → Sample r)
    (ν : ℕ → Fin (r+2) → ℝ) (s₀ : ℕ → ℝ)
    (ha : Tendsto (fun n => (q n).a) atTop atTop) (hn : ∀ n, (q n).Normal)
    (hR : UpperBound (fun n => (q n).scale) (fun n => (q n).a))
    (hH : UpperBound (fun n => (q n).hScale) (fun n => log (q n).a))
    {C D η κ ε : ℝ} (hC : 1 ≤ C) (hD : 0 < D) (hη : 0 < η) (hκ : 0 ≤ κ)
    (hε : 0 < ε) (hε₀ : ε ≤ 1/32) (hε₁ : 16*ε ≤ η/(C*D))
    (hH₁ : ∀ᶠ n in atTop, log (q n).a ≤ D*(q n).hScale)
    (hν : ∀ᶠ n in atTop, 1/(C*(q n).aScale) ≤ -ν n 0 ∧ -ν n 0 ≤ C/(q n).aScale)
    (hs₀ : ∀ᶠ n in atTop, 0 ≤ s₀ n ∧ s₀ n ≤ (1-η)*((q n).a:ℝ))
    (href : ∀ᶠ n in atTop, (q n).m ≤ (ref n).w 0 ∧
      (q n).aScale ≤ C*width (ref n).z.v 0 ∧ width (ref n).z.v 0 ≤ C*(q n).aScale)
    (P : ℝ) :
    ∃ k : ℕ, ∀ᶠ n in atTop, ∀ {t : ℝ} (_ht : t ∈ Set.Icc 0 1) {p : Fin (r+2) → ℂ} {s ξ : ℂ},
      p ∈ EmptyComplex.actualDisk (ref n).z.v (ν n) (((q n).a:ℝ)^(-ε)) →
      ‖s-(s₀ n:ℂ)‖ ≤ κ*(q n).aScale →
      ξ = EmptyComplex.tilt (q n).a (q n).b t (p 0) s →
      ∀ V : LargeBox.Phases r, ‖V‖ ≤ ((q n).a:ℝ)^ε →
      let v := ((ref n).phi false V 0:ℂ)*Complex.I
      let F := multiplier (q n) (p 0+v) s ξ t
      let G := insertionMultiplier (q n) (p 0+v) s ξ t
      let a := ((q n).a:ℝ)
      let R := a^(1/2+4*ε)
      let M := 24*C*atomFactor C κ*exp 1*EmptySign.omega (q n) (ν n 0) (s₀ n)
      ((∀ j : ℕ, ‖((j.factorial:ℂ)⁻¹ * iteratedDeriv j F 0)‖ ≤ exp 1/R^j) ∧
        (∀ u : ℂ, ‖u‖ ≤ a^(1/2+2*ε) → ‖F u-countTaylor F k u‖ ≤ 2*exp 1*a^(-P))) ∧
      ((∀ j : ℕ, ‖((j.factorial:ℂ)⁻¹ * iteratedDeriv j G 0)‖ ≤ M/R^j) ∧
        (∀ u : ℂ, ‖u‖ ≤ a^(1/2+2*ε) → ‖G u-countTaylor G k u‖ ≤ 2*M*a^(-P))) := by
  have ha' : Tendsto (fun n => ((q n).a:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ha
  obtain ⟨k,hk⟩ := eventually_countTaylor_order _ ha' hε P
  refine ⟨k,?_⟩
  filter_upwards [hk,href,eventually_actual_disk_bound q ref (fun n => ν n 0) s₀ ha hn hR hH
    hC hD hη hκ hε hε₀ hε₁ hH₁ hν hs₀ href] with n hk href hb
  intro t ht p s ξ hp hs hξ V hV
  have hA : 0 < (q n).aScale := div_pos ((q n).normal_m_pos (hn n)) (q n).scale_pos
  obtain ⟨⟨hF,hFb⟩,⟨hG,hGb⟩⟩ := hb ht
    (head_close_of_actualDisk (q n) (ref n) (ν n) hA href.2.1 hp) hs hξ V hV
  exact ⟨countTaylor_of_disk hk.1 hk.2.1 hk.2.2 hF hFb,
    countTaylor_of_disk hk.1 hk.2.1 hk.2.2 hG hGb⟩

end
end Foulkes.FixedScale.Transition.EmptyTaylor
