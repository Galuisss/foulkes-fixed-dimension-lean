import Foulkes.FixedScale.Walls.Mask
import Foulkes.FixedScale.LargeBox.WeylCentral

namespace Foulkes.FixedScale.LargeBox
open Filter Topology Equiv Finset Real Walls MeasureTheory Saddle
open scoped Classical
noncomputable section
variable {r : ℕ} (B : Finset (Fin (r+3))) {A δ : ℝ} {G : Subgroup (Perm (Fin (r+3)))}

namespace Saddle
variable {n d : ℕ} {x : Configuration r} (z : Saddle x n d)

def maskedError (G : Subgroup (Perm (Fin (r+3)))) : Phases r → ℂ :=
  z.domain.indicator fun v => z.averagedError G v (retained B v)

theorem masked_bound (h : z.Regular A) (hδ : Admissible r A δ) (hg : z.Cluster G δ)
    (v : Phases r) {ε : ℝ} (hε : 0 ≤ ε)
    (hc : z.scale v ∈ z.domain →
      ∀ i, |spatialPhase (z.scale v) i-retained B (z.scale v) i| ≤ ε*z.inverseLength i) :
    ‖z.maskedError B G (z.scale v)‖ ≤ errorEnvelope A v * ε * wallCost r (wallRadius r δ) := by
  by_cases hv : z.scale v ∈ z.domain
  · rw [maskedError,Set.indicator_of_mem hv]
    exact z.averagedError_bound h hδ hg v hv hε (z.retained_inside B hv) (hc hv)
  rw [maskedError,Set.indicator_of_notMem hv,norm_zero]
  have hr : 0 < wallRadius r δ := by have := hδ.pos; unfold wallRadius; positivity
  exact mul_nonneg (mul_nonneg (errorEnvelope_nonneg _) hε) (by unfold wallCost; positivity)

def errorMass (G : Subgroup (Perm (Fin (r+3)))) :=
  (∏ i, z.sizes i) • ∫ v, z.maskedError B G v

end Saddle

variable {s : CaseSequence r} {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)}

def GrowsOutside (Z : ∀ t, Saddle (s t) (N t) (D t)) : Prop :=
  ∀ i ∉ B, Tendsto (fun t => (Z t).massScale i) atTop atTop

variable {B}

theorem GrowsOutside.displacement_zero (h : GrowsOutside B Z) (v : Phases r) :
    Tendsto (fun t => (Z t).displacement B v) atTop (𝓝 0) := by
  simpa only [displacement,sum_const_zero] using! tendsto_finsetSum Bᶜ (fun i hi =>
    (tendsto_const_nhds (x:=|v i|)).div_atTop (Real.tendsto_sqrt_atTop.comp (h i (mem_compl.mp hi))))

theorem GrowsOutside.error_zero (h : GrowsOutside B Z) (ha : ∀ᶠ t in atTop, (Z t).Regular A)
    (hδ : Admissible r A δ) (hg : ∀ᶠ t in atTop, (Z t).Cluster G δ) (v : Phases r) :
    Tendsto (fun t => (Z t).maskedError B G ((Z t).scale v)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' ((ha.and hg).mono fun t ht =>
    (Z t).masked_bound B ht.1 hδ ht.2 v ((Z t).displacement_nonneg B v)
      (fun _ => (Z t).mask_error B v))
  simpa using ((h.displacement_zero v).const_mul (errorEnvelope A v)).mul_const
    (wallCost r (wallRadius r δ))

theorem GrowsOutside.error_vanish (h : GrowsOutside B Z) (ha : ∀ᶠ t in atTop, (Z t).Regular A)
    (hδ : Admissible r A δ) (hg : ∀ᶠ t in atTop, (Z t).Cluster G δ) :
    Tendsto (fun t => (Z t).errorMass B G) atTop (𝓝 0) := by
  let M := exp (adjustmentConstant r A)*pairCost r*24*wallCost r (wallRadius r δ)
  have hr : 0 < wallRadius r δ := by have := hδ.pos; unfold wallRadius; positivity
  have hm : 0 ≤ M := by have := pairCost_nonneg (r:=r); unfold M wallCost; positivity
  have hp := damping_pos (r:=r) ha.exists.choose_spec.one
  have hu := anisotropic_with_constant (E:=Phases r) volume (half_pos hp) (B:=M+1) (by positivity)
    (fun t => (Z t).scale) (Eventually.of_forall fun t => (Z t).scale_det_pos.ne')
    (f:=fun t => (Z t).maskedError B G) (g:=fun _ => 0)
    ((ha.and hg).mono fun t ht => ((Z t).masked_continuous B ht.1 hδ ht.2).aestronglyMeasurable.indicator
      (Z t).domain_measurable)
    (Eventually.of_forall (h.error_zero ha hδ hg)) (by
      filter_upwards [ha,hg] with t ht hc
      apply Eventually.of_forall
      intro v
      have he := (Z t).masked_bound B ht hδ hc v (by norm_num : (0:ℝ) ≤ 24)
        (fun hv => (Z t).uniform_mask_error B hv)
      refine he.trans ?_
      rw [errorEnvelope,add_mul,one_mul]
      refine Eq.trans_le ?_ (le_add_of_nonneg_right (exp_pos _).le)
      unfold M; ring)
  rw [integral_zero] at hu
  exact hu.congr fun t => by
    rw [abs_of_pos (inv_pos.mpr (Z t).scale_det_pos),(Z t).scale_det,inv_inv,errorMass]

end
end Foulkes.FixedScale.LargeBox
