import Foulkes.Transition.EmptyLocal.WallError
import Foulkes.Transition.EmptyLocal.Prefactor

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Real Filter Topology MeasureTheory Spatial Spatial.Sample Diagonal
open LargeBox (Phases atomPhase window)
open scoped Classical
noncomputable section

variable {r : ℕ}

/-- The central amplitude keeps the frozen angles in the Weyl products and
uses the full singleton factor on the pure spatial contour. -/
def principalKernel (x : Sample r) (B : Finset (Fin (r+2))) (A : Phases r → ℂ) : Phases r → ℂ :=
  (x.inversionDomain false).indicator fun v =>
    A v * x.inversionWeylRatio true (kept B (x.phi false v)) *
      x.inversionSingletonRatio true (x.phi false v) * (Sample.padding false v:ℂ)

private theorem principal_measurable (x : Sample r) (B : Finset (Fin (r+2)))
    (A : Phases r → ℂ) (hA : Measurable A) : Measurable (principalKernel x B A) := by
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
  have hw : Measurable (x.inversionWeylRatio true) := by
    unfold inversionWeylRatio
    simp only [← edges_prod,inversionPoint]
    fun_prop
  have hs : Measurable (x.inversionSingletonRatio true) := by
    unfold inversionSingletonRatio
    simp only [inversionSingletons,inversionPoint,ite_true]
    fun_prop
  have hp : Measurable (Sample.padding (r:=r) false) := by
    change Measurable (fun v : Phases r => exp (-(v 0)^2))
    fun_prop
  exact ((hA.mul (hw.comp (hk.comp hf))).mul (hs.comp hf)).mul (Complex.continuous_ofReal.measurable.comp hp)

variable {s : ℕ → Sample r} {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ} {M : ℝ}

private theorem singletonRatio_limit (h : Profile s B L) (hr : Regime s M) (v : Phases r) :
    Tendsto (fun t => (s t).inversionSingletonRatio true ((s t).phi false v)) atTop (𝓝 1) := by
  simp only [inversionSingletonRatio,inversionSingletons,ite_true,Complex.ofReal_prod,
    ← prod_div_distrib]
  simpa using tendsto_finsetProd univ fun i _ => h.single_limit hr false v i

/-- The frozen angles are retained exactly in the Poisson model. -/
theorem principal_pointwise_limit (h : Profile s B L) (hr : Regime s M)
    (A : ℕ → Phases r → ℂ) (q : Phases r → ℝ)
    (hA : ∀ᵐ v, v ∈ window (offset B) (labels L) →
      Tendsto (fun t => A t v) atTop
        (𝓝 ((exp (-q (cut B v)):ℂ)* ∏ i ∈ offset B, Complex.exp (atomPhase (labels L) v i)))) :
    ∀ᵐ v, Tendsto (fun t => principalKernel (s t) B (A t) v) atTop (𝓝 (model false B L q v)) := by
  filter_upwards [hA,LargeBox.outside_boundary (labels L)] with v hA hv
  rw [model,poissonWeyl,poissonTensor,LargeBox.poisson_product_rows,product_pairs]
  by_cases he : v ∈ window (offset B) (labels L)
  · rw [Set.indicator_of_mem he,limitKernel]
    have hh := (((hA he).mul
      (h.tail_product_limit hr true (v:=v))).mul (singletonRatio_limit h hr v)).mul_const
        (Sample.padding false v:ℂ)
    have hφ (t : ℕ) : (s t).phi true v = (s t).phi false v := rfl
    simp only [hφ,mul_one] at hh
    convert hh.congr' (f₂:=fun t => principalKernel (s t) B (A t) v) ?_ using 2
    · ring
    filter_upwards [h.in_window hr false v hv] with t ht
    rw [principalKernel,Set.indicator_of_mem (ht.mpr he)]
  · rw [Set.indicator_of_notMem he,zero_mul,mul_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [h.in_window hr false v hv] with t ht
    rw [principalKernel,Set.indicator_of_notMem (mt ht.mp he)]

private theorem singletonRatio_bound (x : Sample r) (v : Phases r)
    (hv : x.Inside (1+‖v‖^2) (x.phi false v)) :
    ‖x.inversionSingletonRatio true (x.phi false v)‖ ≤ (legCost*(1+‖v‖^2))^(r+2) :=
  x.singleton_ratio_bound true v hv

theorem eventually_principal_envelope (h : Profile s B L) (hr : Regime s M)
    (A : ℕ → Phases r → ℂ) (N : ℕ) {D : ℝ} (hD : 0 ≤ D)
    (hA : ∀ᶠ t in atTop, ∀ v ∈ (s t).inversionDomain false,
      ‖A t v‖ * Sample.padding false v ≤ D/(1+‖v‖^2)^(N+(r+2))) :
    ∃ C ≥ 0, ∀ᶠ t in atTop, ∀ v, ‖principalKernel (s t) B (A t) v‖ ≤ C/(1+‖v‖^2)^N := by
  obtain ⟨E,hE,he⟩ := h.tail_product_bound hr true
  have hleg := zero_lt_one.trans_le legCost_ge
  refine ⟨D*E*legCost^(r+2),by positivity,?_⟩
  filter_upwards [hA,he,h.inside hr false] with t hA he hi v
  have hpad := Sample.padding_pos false v
  by_cases hv : v ∈ (s t).inversionDomain false
  · rw [principalKernel,Set.indicator_of_mem hv]
    simp only [norm_mul,Complex.norm_real,norm_eq_abs,abs_of_pos hpad]
    rw [mul_right_comm _ _ (Sample.padding false v),mul_right_comm _ _ (Sample.padding false v)]
    refine (mul_le_mul (mul_le_mul (hA v hv) (he _) (norm_nonneg _) (by positivity))
      (singletonRatio_bound (s t) v (hi v)) (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_add,mul_pow]
    field_simp
  rw [principalKernel,Set.indicator_of_notMem hv,norm_zero]
  positivity

/-- The normalized principal spatial integral converges to a strictly positive mass. -/
theorem integral_principal_limit (h : Profile s B L) (hr : Regime s M)
    (A : ℕ → Phases r → ℂ) (q : Phases r → ℝ)
    (hm : ∀ t, Measurable (A t))
    (hA : ∀ᵐ v, v ∈ window (offset B) (labels L) →
      Tendsto (fun t => A t v) atTop
        (𝓝 ((exp (-q (cut B v)):ℂ)* ∏ i ∈ offset B, Complex.exp (atomPhase (labels L) v i))))
    (hEnvelope : ∃ D ≥ 0, ∀ᶠ t in atTop, ∀ v ∈ (s t).inversionDomain false,
      ‖A t v‖ * Sample.padding false v ≤ D/(1+‖v‖^2)^((r+3)+(r+2))) :
    (∀ᶠ t in atTop, Integrable (principalKernel (s t) B (A t))) ∧
      ∃ c : ℝ, 0 < c ∧ Tendsto (fun t => ∫ v, principalKernel (s t) B (A t) v) atTop (𝓝 (c:ℂ)) := by
  obtain ⟨D,hD,hBound⟩ := hEnvelope
  obtain ⟨C,_,hC⟩ := eventually_principal_envelope h hr A (r+3) hD hBound
  have hi := integrable_weight (r:=r) C (N:=r+3) (by omega)
  have hp (t : ℕ) := (principal_measurable (s t) B (A t) (hm t)).aestronglyMeasurable (μ:=volume)
  have ht := principal_pointwise_limit h hr A q hA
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
