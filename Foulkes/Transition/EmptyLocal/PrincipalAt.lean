import Foulkes.Transition.EmptyLocal.MixedRatios
import Foulkes.Transition.EmptyLocal.Prefactor

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Real Filter Topology MeasureTheory Spatial Spatial.Sample Diagonal
open LargeBox (Phases atomPhase window)
open scoped Classical
noncomputable section

variable {r : ℕ}

/-- The central amplitude keeps the frozen angles in the Weyl products and
uses the full singleton factor on the pure spatial contour. -/
def principalKernelAt (x : Sample r) (ν : Fin (r+2) → ℝ) (B : Finset (Fin (r+2))) (A : Phases r → ℂ) : Phases r → ℂ :=
  (x.inversionDomain false).indicator fun v =>
    A v * keptWeylRatio ν B (x.phi false v) *
      singletonRatioAt ν (x.phi false v) * (Sample.padding false v:ℂ)

private theorem principalAt_measurable (x : Sample r) (ν : Fin (r+2) → ℝ) (B : Finset (Fin (r+2)))
    (A : Phases r → ℂ) (hA : Measurable A) : Measurable (principalKernelAt x ν B A) := by
  have hm : MeasurableSet (x.inversionDomain false) :=
    (measurableSet_Ioc.preimage (x.psi_continuous false).measurable).inter
      ((MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)).preimage
        (x.phi_continuous false).measurable)
  apply Measurable.indicator _ hm
  have hf := (x.phi_continuous false).measurable
  have hk : Measurable (kept B) := by
    apply Measurable.of_eval
    intro i
    simp only [kept,blank]
    split <;> fun_prop
  have hw : Measurable (fun φ => inversionWeyl true (mixedPoint ν φ) / (weylAt ν:ℂ)) := by
    simp only [← edges_prod,mixedPoint]
    fun_prop
  have hs : Measurable (singletonRatioAt ν) := by
    unfold singletonRatioAt
    simp only [inversionSingletons,mixedPoint,ite_true]
    fun_prop
  have hp : Measurable (Sample.padding (r:=r) false) := by
    change Measurable (fun v : Phases r => exp (-(v 0)^2))
    fun_prop
  exact ((hA.mul (hw.comp (hk.comp hf))).mul (hs.comp hf)).mul (Complex.continuous_ofReal.measurable.comp hp)

variable {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ} {M : ℝ}

variable {ν : ℕ → Fin (r+2) → ℝ}

/-- The frozen angles are retained exactly in the Poisson model. -/
theorem principalAt_pointwise_limit (h : Profile s B L) (hr : Regime s M)
    (hNear : ∀ i, Tendsto (fun t => exp (ν t i-(s t).z.v i)) atTop (𝓝 1))
    (hν : ∀ᶠ t in atTop, StrictAnti (ν t) ∧ ∀ i, ν t i < 0)
    (hSlack : ∀ᶠ t in atTop, ∀ i, slack (s t).z.v i ≤ 2*slack (ν t) i)
    (A : ℕ → Phases r → ℂ) (q : Phases r → ℝ)
    (hA : ∀ᵐ v, v ∈ window (offset B) (labels L) →
      Tendsto (fun t => A t v) atTop
        (𝓝 ((exp (-q (cut B v)):ℂ)* ∏ i ∈ offset B, Complex.exp (atomPhase (labels L) v i)))) :
    ∀ᵐ v, Tendsto (fun t => principalKernelAt (s t) (ν t) B (A t) v) atTop (𝓝 (model false B L q v)) := by
  filter_upwards [hA,LargeBox.outside_boundary (labels L)] with v hA hv
  rw [model,poissonWeyl,poissonTensor,LargeBox.poisson_product_rows,product_pairs]
  by_cases he : v ∈ window (offset B) (labels L)
  · rw [Set.indicator_of_mem he,limitKernel]
    have hh := (((hA he).mul
      (keptWeylRatio_limit h hr hNear (hν.mono fun _ h => h.1) (v:=v))).mul
      (singletonRatioAt_limit h hr hNear (hν.mono fun _ h => h.2) hSlack v)).mul_const
        (Sample.padding false v:ℂ)
    simp only [mul_one] at hh
    convert hh.congr' (f₂:=fun t => principalKernelAt (s t) (ν t) B (A t) v) ?_ using 2
    · ring
    filter_upwards [h.in_window hr false v hv] with t ht
    rw [principalKernelAt,Set.indicator_of_mem (ht.mpr he)]
  · rw [Set.indicator_of_notMem he,zero_mul,mul_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [h.in_window hr false v hv] with t ht
    rw [principalKernelAt,Set.indicator_of_notMem (mt ht.mp he)]

theorem eventually_principalAt_envelope (h : Profile s B L) (hr : Regime s M)
    (hNear : ∀ i, Tendsto (fun t => exp (ν t i-(s t).z.v i)) atTop (𝓝 1))
    (hν : ∀ᶠ t in atTop, StrictAnti (ν t) ∧ ∀ i, ν t i < 0)
    (hSlack : ∀ᶠ t in atTop, ∀ i, slack (s t).z.v i ≤ 2*slack (ν t) i)
    (A : ℕ → Phases r → ℂ) (N : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hA : ∀ᶠ t in atTop, ∀ v ∈ (s t).inversionDomain false,
      ‖A t v‖ * Sample.padding false v ≤ D/(1+‖v‖^2)^(N+(r+2))) :
    ∃ C ≥ 0, ∀ᶠ t in atTop, ∀ v, ‖principalKernelAt (s t) (ν t) B (A t) v‖ ≤ C/(1+‖v‖^2)^N := by
  obtain ⟨E,hE,he⟩ := eventually_keptWeylRatio_bound h hr hNear (hν.mono fun _ h => h.1)
  refine ⟨D*E*9^(r+2),by positivity,?_⟩
  filter_upwards [hA,he,h.inside hr false,hν,hSlack] with t hA he hi hn hs v
  have hpad := Sample.padding_pos false v
  by_cases hv : v ∈ (s t).inversionDomain false
  · rw [principalKernelAt,Set.indicator_of_mem hv]
    simp only [norm_mul,Complex.norm_real,norm_eq_abs,abs_of_pos hpad]
    rw [mul_right_comm _ _ (Sample.padding false v),mul_right_comm _ _ (Sample.padding false v)]
    refine (mul_le_mul (mul_le_mul (hA v hv) (he _) (norm_nonneg _) (by positivity))
      (singletonRatioAt_bound (s t) hn.2 hs v (hi v)) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_add,mul_pow]
    field_simp
  rw [principalKernelAt,Set.indicator_of_notMem hv,norm_zero]
  positivity

/-- The normalized principal spatial integral converges to a strictly positive mass. -/
theorem integral_principalAt_limit (h : Profile s B L) (hr : Regime s M)
    (hNear : ∀ i, Tendsto (fun t => exp (ν t i-(s t).z.v i)) atTop (𝓝 1))
    (hν : ∀ᶠ t in atTop, StrictAnti (ν t) ∧ ∀ i, ν t i < 0)
    (hSlack : ∀ᶠ t in atTop, ∀ i, slack (s t).z.v i ≤ 2*slack (ν t) i)
    (A : ℕ → Phases r → ℂ) (q : Phases r → ℝ)
    (hm : ∀ t, Measurable (A t))
    (hA : ∀ᵐ v, v ∈ window (offset B) (labels L) →
      Tendsto (fun t => A t v) atTop
        (𝓝 ((exp (-q (cut B v)):ℂ)* ∏ i ∈ offset B, Complex.exp (atomPhase (labels L) v i))))
    (hEnvelope : ∃ D ≥ 0, ∀ᶠ t in atTop, ∀ v ∈ (s t).inversionDomain false,
      ‖A t v‖ * Sample.padding false v ≤ D/(1+‖v‖^2)^((r+3)+(r+2))) :
    (∀ᶠ t in atTop, Integrable (principalKernelAt (s t) (ν t) B (A t))) ∧
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun t => ∫ v, principalKernelAt (s t) (ν t) B (A t) v) atTop (𝓝 (c:ℂ)) := by
  obtain ⟨D,hD,hBound⟩ := hEnvelope
  obtain ⟨C,_,hC⟩ := eventually_principalAt_envelope h hr hNear hν hSlack A (r+3) hD hBound
  have hi := integrable_weight (r:=r) C (N:=r+3) (by omega)
  have hp (t : ℕ) := (principalAt_measurable (s t) (ν t) B (A t) (hm t)).aestronglyMeasurable (μ:=volume)
  have ht := principalAt_pointwise_limit h hr hNear hν hSlack A q hA
  refine ⟨hC.mono fun t hh => hi.mono' (hp t) (ae_of_all _ hh),?_⟩
  have he : Integrable (model false B L q) := by
    apply hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hp ht)
    exact ht.mono fun v hv => le_of_tendsto hv.norm (hC.mono fun _ hh => hh v)
  obtain ⟨c,hc,hEq⟩ := model_pos false (h.strict hr) he
  refine ⟨c,hc,?_⟩
  rw [← hEq]
  exact tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hp)
    (hC.mono fun _ hh => ae_of_all _ hh) hi ht

end
end Foulkes.FixedScale.Transition.EmptyLocal
