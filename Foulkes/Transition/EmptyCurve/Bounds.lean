import Foulkes.Transition.EmptyCurve.Path
import Foulkes.Transition.EmptySign.Compare
import Foulkes.Transition.EmptyLocal.ActualPrefactor

namespace Foulkes.FixedScale.Transition.EmptyCurve

open Real Filter Topology Set Spatial
open scoped Topology
noncomputable section

variable {r : ℕ} {q : CaseSequence r} {z : ℕ → Sample r} {κ ε : ℝ}
    {w : ℕ → ℝ → Fin (r+2) → ℝ} {s : ℕ → ℝ → ℝ}

theorem RealPath.eventually_insertion_polynomial (h : RealPath q z κ ε w s) (hr : Assembly.RangeData q) :
    ∃ D : ℝ, ∀ᶠ n in atTop, ∀ θ ∈ Icc (0:ℝ) 1,
      ((q n).a:ℝ)^(-D) ≤ actualInsertion (q n) (w n θ) (s n θ) θ := by
  by_contra! hf
  have hg (k : ℕ) : ∃ᶠ n in atTop, ∃ θ ∈ Icc (0:ℝ) 1,
      actualInsertion (q n) (w n θ) (s n θ) θ < ((q n).a:ℝ)^(-(k:ℝ)) := by
    simpa only [not_eventually,not_forall,not_le,and_assoc] using hf (k:ℝ)
  obtain ⟨φ,hφ,hφ'⟩ := extraction_forall_of_frequently hg
  choose θ hθ hUpper using hφ'
  let q' := q ∘ φ
  let w' (n : ℕ) := w (φ n) (θ n)
  let s' (n : ℕ) := s (φ n) (θ n)
  let ξ (n : ℕ) := tilt (q' n) (w' n) (s' n) (θ n)
  have hr' : Assembly.RangeData q' := hr.comp hφ.tendsto_atTop
  have hPoint : ∀ᶠ n in atTop, PathPoint (q' n) (z (φ n)) κ ε (θ n) (w' n) (s' n) :=
    (hφ.tendsto_atTop.eventually h.point).mono fun n hp => hp (θ n) (hθ n)
  have hρ := (tendsto_rpow_neg_atTop h.rate_pos).comp hr'.a_large
  have hClose : ∀ᶠ n in atTop, ∀ i, |w' n i-(h.reference (φ n)).v i| * width (h.reference (φ n)).v i ≤ 1/4 := by
    filter_upwards [hPoint,hρ.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with n hp hsmall i
    exact (hp.close i).trans hsmall.le
  have hξ : Tendsto ξ atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a:=fun n => 4*(((q' n).a:ℝ)^(-ε))^2)
      (hPoint.mono fun n hp => ?_) ?_
    · rw [Real.norm_eq_abs]
      exact hp.small_tilt
    · simpa only [Function.comp_apply, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero] using (hρ.pow 2).const_mul 4
  obtain ⟨p,hp,hsmall⟩ := h.count_lower
  have hCount : ∀ᶠ n in atTop, p*(q' n).scale ≤ s' n ∧ s' n ≤ (1-2*κ)*(q' n).a := by
    filter_upwards [hPoint,hφ.tendsto_atTop.eventually hsmall] with n hy hl
    exact ⟨hl (θ n) (hθ n),hy.count.2.le⟩
  obtain ⟨L,U,P,hL,_,_,hCmp⟩ := EmptySign.eventually_reference_insertion_compare_omega q'
    (fun n => h.reference (φ n)) w' θ s' ξ hp (mul_pos (by norm_num) h.buffer_pos)
    hr'.large hr'.normal hr'.small hr'.colors hr'.scale hr'.horizon hξ
    (Eventually.of_forall fun n => (hr'.normal n).2.2.1)
    (hPoint.mono fun n hpt => hpt.countPoint h.buffer_pos.le (hθ n)) hClose hCount
  have hLarge : ∀ᶠ n in atTop, L⁻¹ ≤ ((q' n).a:ℝ) := hr'.a_large.eventually_ge_atTop _
  have hIndex : ∀ᶠ n : ℕ in atTop, P+1 ≤ (n:ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  obtain ⟨n,hcmp,hn,hk⟩ := (hCmp.and (hLarge.and hIndex)).exists
  have ha₁ : (1:ℝ) ≤ (q' n).a := by exact_mod_cast ((by decide : 1 ≤ 2).trans (q' n).a_ge_two)
  have hInv : ((q' n).a:ℝ)⁻¹ ≤ L := inv_le_comm₀ (q' n).a_pos hL |>.mpr hn
  have hlo : ((q' n).a:ℝ)^(-(n:ℝ)) ≤ actualInsertion (q' n) (w' n) (s' n) (θ n) := by
    calc
      _ ≤ ((q' n).a:ℝ)^(-(P+1)) := rpow_le_rpow_of_exponent_le ha₁ (neg_le_neg hk)
      _ = ((q' n).a:ℝ)⁻¹*((q' n).a:ℝ)^(-P) := by
        rw [show -(P+1) = -1 + -P by ring,rpow_add (q' n).a_pos,rpow_neg_one]
      _ ≤ L*EmptySign.omega (q' n) (w' n 0) (s' n) :=
        mul_le_mul hInv hcmp.2.2 (rpow_nonneg (q' n).a_pos.le _) hL.le
      _ ≤ _ := hcmp.1
  exact (hUpper n).not_ge hlo

theorem RealPath.eventually_prefactor_polynomial (h : RealPath q z κ ε w s) (hr : Assembly.RangeData q) :
    ∀ᶠ n in atTop, ∀ θ ∈ Icc (0:ℝ) 1, ((q n).a:ℝ)^(-(EmptyLocal.actualPrefactorPower r:ℝ)) ≤
      EmptyLocal.spatialPrefactorAt (z n) (w n θ) := by
  have hHead := EmptyOrder.eventually_reference_head_separated q hr.large hr.normal hr.small hr.colors hr.scale hr.horizon
  have hBase := EmptyOrder.eventually_weyl_base_le_a_sq q hr.large hr.normal hr.scale hr.horizon
  have hVar := (h.regime hr).variance_grows.eventually_ge_atTop 1
  have hUpper : ∀ᶠ n in atTop, (z n).w 0 ≤ ((z n).d:ℝ)^2 := by
    filter_upwards [hr.small.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
      hr.a_large.eventually_ge_atTop (2*(r+2:ℝ))] with n hs hn
    rw [h.weights n,h.degree n,ActiveReal.loads_head]
    have h1 := (div_le_iff₀ (sq_pos_of_pos (q n).a_pos)).mp hs.le
    have h2 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2*(r+2:ℝ)) hn 2
    nlinarith only [h1,h2,sq_nonneg (r:ℝ)]
  filter_upwards [h.point,h.eventually_near hr,hHead,hBase,hVar,hUpper] with n hp hn hh hb hv hu θ hθ
  have hL : StrictAnti (z n).L := h.index n ▸ ActiveReal.indices_strict (q n)
  have hpt := hp θ hθ
  have hh' := hh (z n) (h.degree n) (h.reference_tilt n) (h.index n)
  have hord := EmptyOrder.real_order_gap (q n) (z n) (h.degree n) hL (w n θ) (hn θ hθ) hh'
    hθ (hpt.countPoint h.buffer_pos.le hθ).tilt hpt.loads
  rw [rpow_def_of_pos (q n).a_pos,mul_comm (log ((q n).a:ℝ))]
  exact EmptyLocal.actualSpatialPrefactor_polynomial (q n) (z n) (w n θ) (h.degree n)
    (q n).a_le_b hb (hn θ hθ) hord.2.2.2 hL hu hv

theorem RealPath.eventually_emptyCount (h : RealPath q z κ ε w s) (hr : Assembly.RangeData q)
    (hIntegral : ActualIntegralBound q (fun n => cutoff (q n) κ) z w s) :
    ∀ᶠ n in atTop, Nonempty (EmptyCount (q n)) := by
  obtain ⟨C,hC,hRef⟩ := EmptyEndpoints.reference_bounds_of_samples q z (h.regime hr)
    (Eventually.of_forall h.weights)
  obtain ⟨D,hD⟩ := h.eventually_insertion_polynomial hr
  exact eventually_emptyCount_of_actualIntegral q (fun n => cutoff (q n) κ) z w s
    hr.large hr.normal (Configuration.legal_eventually hr.small) hr.scale hr.horizon hC h.buffer_pos
    hRef (h.eventually_mixedEndpoint hr) (Eventually.of_forall h.cut_le) (Eventually.of_forall h.row)
    h.stationary hD (h.eventually_prefactor_polynomial hr) hIntegral

end
end Foulkes.FixedScale.Transition.EmptyCurve
