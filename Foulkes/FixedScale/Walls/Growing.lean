import Foulkes.FixedScale.Walls.Stability
import Foulkes.FixedScale.LargeBox.Joint

namespace Foulkes.FixedScale.LargeBox
open Filter Topology Equiv Finset Real Walls MeasureTheory Saddle
open scoped Classical
noncomputable section
variable {r : ℕ} {A C : ℝ}
    {s : CaseSequence r} {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)}

theorem Saddle.principal_empty {n d : ℕ} {x : Configuration r} (z : Saddle x n d)
    (h : z.Regular A) (G : Subgroup (Perm (Fin (r+3)))) :
    z.principal ∅ G = z.averagedKernel G := by
  have he (v : Phases r) : z.weyl (retained ∅ v) = (z.leading:ℂ) := by
    simp [weyl,retained,vandermondeFactor,leading,gap]
  funext v
  rw [principal,he,div_self (Complex.ofReal_ne_zero.mpr (z.leading_pos h).ne'),mul_one]

theorem Growing.principal_limit (hg : Growing Z) (h : ∀ᶠ t in atTop, (Z t).Regular A)
    (hr : RowLimits s) {q : Phases r → ℝ} (hq : ∀ v, Tendsto (fun t => (Z t).halfForm v) atTop (𝓝 (q v))) :
    Tendsto (fun t => (Z t).principalMass ∅ (rowGroup s)) atTop
      (𝓝 (Complex.ofReal (∫ v, exp (-q v)))) := by
  obtain ⟨δ,hδ,hd⟩ := (hr.cluster h).exists
  let G := rowGroup s
  let f := fun t => (Z t).domain.indicator ((Z t).averagedKernel G)
  have hm : ∀ᶠ t in atTop, AEStronglyMeasurable (f t) volume := by
    filter_upwards [h,hd] with t ht he
    exact ((Z t).averagedKernel_continuous ht hδ he).aestronglyMeasurable.indicator
      (Z t).domain_measurable
  have hl (v : Phases r) :
      Tendsto (fun t => f t ((Z t).scale v)) atTop (𝓝 (exp (-q v):ℂ)) :=
    (hg.mean_limit h hr v (hq v)).congr' ((hg.in_domain v).mono fun t ht =>
      (Set.indicator_of_mem ht _).symm)
  have hu := anisotropic_with_constant (E:=Phases r) volume
    (half_pos (damping_pos (r:=r) h.exists.choose_spec.one)) (exp_pos (adjustmentConstant r A))
    (fun t => (Z t).scale) (Eventually.of_forall fun t => (Z t).scale_det_pos.ne') hm
    (g:=fun v => (exp (-q v):ℂ)) (Eventually.of_forall hl) (by
      filter_upwards [h,hd] with t ht he
      apply Eventually.of_forall
      intro v
      by_cases hv : (Z t).scale v ∈ (Z t).domain
      · unfold f; rw [Set.indicator_of_mem hv]
        exact (Z t).averagedKernel_bound ht hδ he v hv
      · unfold f; rw [Set.indicator_of_notMem hv,norm_zero]; positivity)
  rw [integral_complex_ofReal] at hu
  apply hu.congr'
  filter_upwards [h] with t ht
  rw [abs_of_pos (inv_pos.mpr (Z t).scale_det_pos),(Z t).scale_det,inv_inv,principalMass,
    (Z t).principal_empty ht]

/-- The exact Weyl integral converges to its Gaussian prediction whenever
every shifted row grows, also when several rows are equal. -/
theorem Growing.full_limit (hg : Growing Z) (h : ∀ᶠ t in atTop, (Z t).Regular A)
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (hC : 1 ≤ C)
    (hd : ∀ᶠ t in atTop, (D t:ℝ) ≤ C*N t)
    (hr : RowLimits s) {q : Phases r → ℝ} (hq : ∀ v, Tendsto (fun t => (Z t).halfForm v) atTop (𝓝 (q v))) :
    Tendsto (fun t => (Z t).fullMass) atTop (𝓝 (Complex.ofReal (∫ v,exp (-q v)))) := by
  have he := principal_reduction h ha hC hd hr
    (show GrowsOutside ∅ Z from fun i _ => hg i) (by simp [Fixes])
  simpa only [sub_add_cancel,zero_add] using he.add (hg.principal_limit h hr hq)

theorem Growing.positive (hg : Growing Z) (h : ∀ᶠ t in atTop, (Z t).Regular A)
    (ha : Tendsto (fun t => (s t).a) atTop atTop) (hC : 1 ≤ C)
    (hd : ∀ᶠ t in atTop, (D t:ℝ) ≤ C*N t) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ c : ℝ, 0 < c ∧
      Tendsto (fun t => (Z (φ t)).fullMass.re) atTop (𝓝 c) := by
  obtain ⟨φ,hφ,B,hpos,hq⟩ := form_subsequence Z h
  obtain ⟨ψ,hψ,hr⟩ := row_subsequence (s ∘ φ)
  let Y : ∀ t, Saddle (s (φ (ψ t))) (N (φ (ψ t))) (D (φ (ψ t))) := fun t => Z (φ (ψ t))
  have ht := (hφ.comp hψ).tendsto_atTop
  have hy : Growing Y := fun i => (hg i).comp ht
  refine ⟨φ ∘ ψ,hφ.comp hψ,∫ v, exp (-B v v),realGaussian_positive volume B hpos,?_⟩
  exact (Complex.continuous_re.tendsto _).comp (hy.full_limit (ht.eventually h) (ha.comp ht) hC (ht.eventually hd)
    hr (q:=fun v => B v v) (fun v => (hq v).comp hψ.tendsto_atTop))

end
end Foulkes.FixedScale.LargeBox
