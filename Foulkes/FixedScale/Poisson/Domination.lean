import Foulkes.FixedScale.Poisson.Window

namespace Foulkes.FixedScale.LargeBox
open Finset Real Filter Topology Saddle MeasureTheory
open scoped Classical
noncomputable section

theorem gaussian_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : E => exp (-(c*‖v‖^2))) μ := by
  let p := (Module.finrank ℝ E:ℝ)+1
  have hp : 0 < p := by unfold p; positivity
  have hh := TauCeti.integrable_rpow_neg_one_add_mul_norm_sq μ
    (c:=c/p) (r:=2*p) (by positivity) (by unfold p;linarith [Nat.cast_nonneg (α:=ℝ) (Module.finrank ℝ E)])
  apply hh.mono' (by fun_prop)
  filter_upwards with v
  have hu := log_le_sub_one_of_pos (by positivity : 0 < 1+c/p*‖v‖^2)
  rw [norm_eq_abs,abs_of_pos (exp_pos _),Real.rpow_def_of_pos (by positivity),exp_le_exp,
    show -(2*p)/2 = -p by ring]
  have he : c/p*‖v‖^2*p = c*‖v‖^2 := by field_simp
  linarith only [he,mul_le_mul_of_nonneg_right hu hp.le]

variable {r : ℕ} {s : CaseSequence r} {B : Finset (Fin (r+3))} {L : Fin (r+3) → ℕ}
    {N D : ℕ → ℕ} {Z : ∀ t, Saddle (s t) (N t) (D t)} {A : ℝ}

def poissonProduct (B : Finset (Fin (r+3))) (L : Fin (r+3) → ℕ)
    (q : Phases r → ℝ) : Phases r → ℂ :=
  (window B L).indicator fun v => (exp (-q (blank B v)):ℂ) *
    (∏ i ∈ B, Complex.exp (atomPhase L v i)) * frozenLimit B L v

def Saddle.localTerm {n d : ℕ} {x : Configuration r} (z : Saddle x n d)
    (B : Finset (Fin (r+3))) (G : Subgroup (Equiv.Perm (Fin (r+3)))) :=
  z.domain.indicator (z.principal B G)

theorem TailProfile.local_limit (h : TailProfile s B L) (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hz : ∀ᶠ t in atTop, (Z t).Regular A) (hr : RowLimits s)
    {q : Phases r → ℝ} (hq : ∀ v, Tendsto (fun t => (Z t).halfForm v) atTop (𝓝 (q v))) :
    ∀ᵐ v, Tendsto (fun t => (Z t).localTerm B (rowGroup s) ((Z t).scale v))
       atTop (𝓝 (poissonProduct B L q v)) := by
  filter_upwards [outside_boundary L] with v hv
  by_cases he : v ∈ window B L
  · rw [poissonProduct,Set.indicator_of_mem he]
    refine ((h.mean_limit ha hz hr v (hq _)).mul (h.weyl_limit ha hz v)).congr' ?_
    filter_upwards [h.in_window Z ha v hv] with t ht
    exact (Set.indicator_of_mem (ht.mpr he) ((Z t).principal B (rowGroup s))).symm
  · rw [poissonProduct,Set.indicator_of_notMem he]
    apply tendsto_const_nhds.congr'
    filter_upwards [h.in_window Z ha v hv] with t ht
    exact (Set.indicator_of_notMem (mt ht.mp he) ((Z t).principal B (rowGroup s))).symm

theorem TailProfile.product_limit (h : TailProfile s B L) (ha : Tendsto (fun t => (s t).a) atTop atTop)
    (hz : ∀ᶠ t in atTop, (Z t).Regular A) (hr : RowLimits s)
    {q : Phases r → ℝ} (hq : ∀ v, Tendsto (fun t => (Z t).halfForm v) atTop (𝓝 (q v))) :
    Integrable (poissonProduct B L q) ∧
      Tendsto (fun t => (Z t).principalMass B (rowGroup s)) atTop
        (𝓝 (∫ v, poissonProduct B L q v)) := by
  let f (t : ℕ) := (Z t).localTerm B (rowGroup s)
  obtain ⟨δ,hδ,hg⟩ := (hr.cluster hz).exists
  have hf : ∀ᶠ t in atTop, AEStronglyMeasurable (f t) volume :=
    (hz.and hg).mono fun t ht =>
      ((Z t).principal_continuous ht.1 hδ ht.2 B).aestronglyMeasurable.indicator
        (Z t).domain_measurable
  let c := damping r A/2
  let M := exp (adjustmentConstant r A) * frozenBound B L
  have hc : 0 < c := half_pos (damping_pos hz.exists.choose_spec.one)
  have hm : 0 < M := mul_pos (exp_pos _) h.bound_pos
  have hu : ∀ᶠ t in atTop, ∀ v, ‖f t ((Z t).scale v)‖ ≤ M*exp (-(c*‖v‖^2)) := by
    filter_upwards [hz,hg,h.weyl_bound ha hz] with t ht he hw
    intro v
    unfold f localTerm
    by_cases hv : (Z t).scale v ∈ (Z t).domain
    · rw [Set.indicator_of_mem hv,Saddle.principal,norm_mul]
      exact (mul_le_mul ((Z t).averagedKernel_bound ht hδ he v hv) (hw _)
        (norm_nonneg _) (by positivity)).trans_eq (by unfold M c;ring)
    rw [Set.indicator_of_notMem hv,norm_zero]; positivity
  have hl := h.local_limit ha hz hr hq
  constructor
  · obtain ⟨k,hk⟩ := eventually_atTop.mp hf
    have hmeas : AEStronglyMeasurable (poissonProduct B L q) volume := by
      apply aestronglyMeasurable_of_tendsto_ae atTop
        (f:=fun t : ℕ => fun v => f (t+k) ((Z (t+k)).scale v))
      · exact fun t => (hk _ (Nat.le_add_left _ _)).comp_quasiMeasurePreserving
          (Measure.LinearMap.quasiMeasurePreserving volume _ (Z (t+k)).scale_det_pos.ne')
      exact hl.mono fun _ ht => ht.comp (tendsto_add_atTop_nat k)
    apply ((gaussian_integrable (E:=Phases r) volume hc).const_mul M).mono' hmeas
    exact hl.mono fun v ht => le_of_tendsto ht.norm (hu.mono fun t hb => hb v)
  · have H := anisotropic_with_constant volume hc hm (fun t => (Z t).scale)
      (Eventually.of_forall fun t => (Z t).scale_det_pos.ne') hf hl
      (hu.mono fun _ ht => Eventually.of_forall ht)
    exact H.congr fun t => by
      rw [abs_of_pos (inv_pos.mpr (Z t).scale_det_pos),(Z t).scale_det,inv_inv];rfl

end
end Foulkes.FixedScale.LargeBox
