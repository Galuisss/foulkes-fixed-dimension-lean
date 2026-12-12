import Foulkes.Transition.EmptyLocal.PrimaryWall
import Foulkes.Transition.EmptyLocal.TwoErrors
import Foulkes.Transition.EmptyLocal.MixedClusters

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Real Filter Topology MeasureTheory Equiv Spatial Spatial.Sample Walls
open LargeBox (Phases atomPhase window)
open LargeBox.Saddle (chord)
open scoped Classical
noncomputable section

variable {r : ℕ}

/-- The data from the analytic approximation on one orbit-invariant central domain. -/
structure DiskAmplitude (x : Sample r) (ν : Fin (r+2) → ℝ)
    (G : Subgroup (Perm (Fin (r+2)))) (R δ C : ℝ) (F : ChamberAmplitude r) : Prop where
  relabel : ∀ v ∈ x.inversionDomain false ∩ centralDomain x G R, ∀ σ : G,
    F v (base ν ∘ σ.val) = F (x.orbit false σ.val v) (base ν)
  bound : ∀ v ∈ x.inversionDomain false ∩ centralDomain x G R, ∀ σ : G,
    ∀ p ∈ disk (ν ∘ σ.val) (slack x.z.v ∘ σ.val) (δ/(1+‖v‖^2)),
      DifferentiableAt ℂ (F v) p ∧
      ‖F v p‖ ≤ C/(1+‖v‖^2)^((r+3)+2*wallDegree r+(r+2))

private theorem orbit_one (x : Sample r) (v : Phases r) : x.orbit false 1 v = v := by
  funext i
  have h : (Spatial.extend (1 : Perm (Fin (r+2)))).symm i = i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  rw [Sample.orbit,h,Spatial.Saddle.scale_eval,mul_div_cancel₀ _ (x.z.sizes_pos false i).ne']

private theorem compact_centralDomain (x : Sample r) (G : Subgroup (Perm (Fin (r+2)))) (R : ℝ) :
    IsCompact (centralDomain x G R) := by
  refine (isCompact_closedBall (0 : Phases r) R).of_isClosed_subset (centralDomain_closed x G R) ?_
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right]
  have h := hv (1:G)
  change ‖x.orbit false 1 v‖ ≤ R at h
  rwa [orbit_one] at h

private theorem DiskAmplitude.base_bound {x : Sample r} {ν : Fin (r+2) → ℝ}
    {G : Subgroup (Perm (Fin (r+2)))} {R δ C : ℝ} {F : ChamberAmplitude r}
    (h : DiskAmplitude x ν G R δ C F) (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    {v : Phases r} (hv : v ∈ x.inversionDomain false ∩ centralDomain x G R) :
    ‖F v (base ν)‖ ≤ C := by
  have ht : base ν ∈ disk (ν ∘ (1:G).val) (slack x.z.v ∘ (1:G).val) (δ/(1+‖v‖^2)) := by
    intro i
    simp only [Subgroup.coe_one,Equiv.Perm.one_apply,Function.comp_apply,base,sub_self,norm_zero]
    exact mul_nonneg (div_nonneg hδ (by positivity)) (slack_pos x.z.neg i).le
  exact (h.bound v hv 1 _ ht).2.trans (div_le_self hC
    (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _))))

private theorem integrable_taylor_of_bound (x : Sample r) (ν : Fin (r+2) → ℝ)
    (G : Subgroup (Perm (Fin (r+2)))) (R : ℝ) (F : ChamberAmplitude r)
    (hF : Measurable (fun v => F v (base ν))) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ v ∈ x.inversionDomain false ∩ centralDomain x G R, ‖F v (base ν)‖ ≤ C) :
    Integrable (taylorCorrection x ν G R F) := by
  let D := x.inversionDomain false ∩ centralDomain x G R
  let g (v : Phases r) := chamberSingletonRatio ν (x.phi false v) (base ν) *
    inversionWeyl true (leg (x.phi false v) (base ν)) / (weylAt ν:ℂ)
  have hφ := x.phi_continuous false
  have hg : Continuous g := by
    unfold g chamberSingletonRatio
    simp only [← edges_prod,inversionSingletons,ite_true,leg,chord]
    fun_prop
  have hDom : MeasurableSet (x.inversionDomain false) :=
    (measurableSet_Ioc.preimage (x.psi_continuous false).measurable).inter
      ((MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)).preimage hφ.measurable)
  have hD : MeasurableSet D := hDom.inter (centralDomain_closed x G R).measurableSet
  have hDC : D ⊆ centralDomain x G R := Set.inter_subset_right
  have hc := compact_centralDomain x G R
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  have hLt : volume D < ⊤ := (measure_mono hDC).trans_lt hc.measure_lt_top
  have hi : IntegrableOn (fun v => F v (base ν)*g v) D := by
    refine IntegrableOn.of_bound hLt (hF.mul hg.measurable).aestronglyMeasurable
      (C*max M 0) ?_
    filter_upwards [ae_restrict_mem hD] with v hv
    rw [norm_mul]
    exact mul_le_mul (hB v hv) ((hM _ (hDC hv)).trans (le_max_left _ _)) (norm_nonneg _) hC
  refine (hi.integrable_indicator hD).congr (Eventually.of_forall fun v => ?_)
  change D.indicator (fun v => F v (base ν)*g v) v = taylorCorrection x ν G R F v
  by_cases hv : v ∈ D
  · rw [taylorCorrection,Set.indicator_of_mem hv,Set.indicator_of_mem hv]
    unfold g
    ring
  · rw [taylorCorrection,Set.indicator_of_notMem hv,Set.indicator_of_notMem hv]

private theorem primary_eq_taylor (x : Sample r) (ν : Fin (r+2) → ℝ)
    (G : Subgroup (Perm (Fin (r+2)))) (R : ℝ) (A : Phases r → ℂ) (P : ChamberAmplitude r)
    (hP : ∀ v ∈ x.inversionDomain false ∩ centralDomain x G R, P v (base ν) = A v*padding (v 0)) :
    fullPrimaryKernelAt x ν ((centralDomain x G R).indicator A) =
      taylorCorrection x ν G R P := by
  funext v
  by_cases hD : v ∈ x.inversionDomain false
  · by_cases hU : v ∈ centralDomain x G R
    · have hv : v ∈ x.inversionDomain false ∩ centralDomain x G R := ⟨hD,hU⟩
      rw [fullPrimaryKernelAt,Set.indicator_of_mem hD,taylorCorrection,Set.indicator_of_mem hv,
        Set.indicator_of_mem hU,hP v hv]
      have he : leg (x.phi false v) (base ν) = mixedPoint ν (x.phi false v) := by
        funext i
        simp only [leg,mixedPoint,base,LargeBox.Saddle.chord,Complex.ofReal_exp]
      simp only [chamberSingletonRatio,he,singletonRatioAt,padding,Sample.padding,Bool.false_eq_true,ite_false]
      ring
    · have hDU : v ∉ x.inversionDomain false ∩ centralDomain x G R := fun h => hU h.2
      rw [fullPrimaryKernelAt,Set.indicator_of_mem hD,taylorCorrection,
        Set.indicator_of_notMem hDU,Set.indicator_of_notMem hU]
      simp
  · rw [fullPrimaryKernelAt,Set.indicator_of_notMem hD,taylorCorrection,Set.indicator_of_notMem (fun h => hD h.1)]

set_option maxHeartbeats 1200000 in
/-- Assemble the actual mixed-saddle derivative integral from the primary
amplitude, the Taylor correction, and the two remaining absolute errors. -/
theorem integral_actualKernelAt_limit {s : ℕ → Sample r} {ν : ℕ → Fin (r+2) → ℝ}
    {B : Finset (Fin (r+2))} {L : Fin (r+2) → ℕ} {M : ℝ}
    (hProfile : Profile s B L) (hr : Regime s M) (hNear : ReferenceNear s ν)
    (hν : ∀ᶠ n in atTop, StrictAnti (ν n))
    (R : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (P F : ℕ → ChamberAmplitude r) (A : ℕ → Phases r → ℂ) (Q : Phases r → ℝ)
    (hAmeas : ∀ n, Measurable (A n)) (hFmeas : ∀ n, Measurable (fun v => F n v (base (ν n))))
    {δ₁ C : ℝ} (hδ₁ : 0 < δ₁) (hδ₁' : δ₁ ≤ 1/4) (hC : 0 ≤ C)
    (hClose : ∀ᶠ n in atTop, ∀ i j, i < j →
      dividedGap (ν n) (slack (s n).z.v) (i,j) ≤ δ₁ → swap i j ∈ cluster s true)
    (hBase : ∀ᶠ n in atTop, ∀ v ∈ (s n).inversionDomain false ∩ centralDomain (s n) (cluster s true) (R n),
      P n v (base (ν n)) = A n v*padding (v 0))
    (hP : ∀ᶠ n in atTop, DiskAmplitude (s n) (ν n) (cluster s true) (R n) δ₁ C (P n))
    (hA : ∀ᵐ v, v ∈ window (offset B) (labels L) →
      Tendsto (fun n => A n v) atTop
        (𝓝 ((exp (-Q (cut B v)):ℂ)* ∏ i ∈ offset B, Complex.exp (atomPhase (labels L) v i))))
    (δ₂ ε₂ : ℕ → ℝ)
    (hε₂ : Tendsto (fun n => ε₂ n/δ₂ n^wallDegree r) atTop (𝓝 0))
    (hF : ∀ᶠ n in atTop, 0 < δ₂ n ∧ δ₂ n ≤ δ₁ ∧ 0 ≤ ε₂ n ∧
      DiskAmplitude (s n) (ν n) (cluster s true) (R n) (δ₂ n) (ε₂ n) (F n))
    (q : ℕ → Configuration r) (J : ℕ → ℕ) (θ S ω : ℕ → ℝ)
    (hOuter : Tendsto (fun n => ∫ v,
      actualKernelAt (s n) (ν n) (q n) (J n) (θ n) (S n) (ω n) v -
        (centralDomain (s n) (cluster s true) (R n)).indicator
          (actualKernelAt (s n) (ν n) (q n) (J n) (θ n) (S n) (ω n)) v) atTop (𝓝 0))
    (hTail : Tendsto (fun n => ∫ v,
      (centralDomain (s n) (cluster s true) (R n)).indicator
        (actualKernelAt (s n) (ν n) (q n) (J n) (θ n) (S n) (ω n)) v -
      fullPrimaryKernelAt (s n) (ν n) ((centralDomain (s n) (cluster s true) (R n)).indicator (A n)) v -
      taylorCorrection (s n) (ν n) (cluster s true) (R n) (F n) v) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => ∫ v,
      actualKernelAt (s n) (ν n) (q n) (J n) (θ n) (S n) (ω n) v) atTop (𝓝 (c:ℂ)) := by
  let G := cluster s true
  let U (n : ℕ) := centralDomain (s n) G (R n)
  let A₀ (n : ℕ) := (U n).indicator (A n)
  let f (n : ℕ) := actualKernelAt (s n) (ν n) (q n) (J n) (θ n) (S n) (ω n)
  let g (n : ℕ) := fullPrimaryKernelAt (s n) (ν n) (A₀ n)
  let e (n : ℕ) := taylorCorrection (s n) (ν n) G (R n) (F n)
  let C₁ := C*singletonCost^(r+2)
  have hU (n : ℕ) : MeasurableSet (U n) := (centralDomain_closed _ _ _).measurableSet
  have hA₀m (n : ℕ) : Measurable (A₀ n) := (hAmeas n).indicator (hU n)
  have hA₀ : ∀ᵐ v, v ∈ window (offset B) (labels L) →
      Tendsto (fun n => A₀ n v) atTop
        (𝓝 ((exp (-Q (cut B v)):ℂ)* ∏ i ∈ offset B, Complex.exp (atomPhase (labels L) v i))) := by
    filter_upwards [hA] with v hA hv
    refine (hA hv).congr' ?_
    filter_upwards [eventually_mem_centralDomain hr hR v] with n hn
    exact (Set.indicator_of_mem hn _).symm
  have hδ₁'' : δ₁ ≤ 1 := hδ₁'.trans (by norm_num)
  have hShell := hNear.slack_bounds
  have hν₀ : ∀ᶠ n in atTop, StrictAnti (ν n) ∧ ∀ i, ν n i < 0 :=
    hν.and (hShell.mono fun _ h => h.1)
  have hs := hShell.mono (fun _ h i => (h.2 i).1)
  have hInside := hProfile.inside hr false
  have hSubset := eventually_mixed_disk_inclusion hNear
  have hQ : ∀ᶠ n in atTop, ∀ v ∈ (s n).inversionDomain false,
      ‖A₀ n v‖ * Sample.padding false v ≤ C/(1+‖v‖^2)^((r+3)+(r+2)) := by
    filter_upwards [hP,hBase] with n hP hBase v hv
    by_cases hV : v ∈ U n
    · have ht : base (ν n) ∈ disk (ν n ∘ (1:G).val) (slack (s n).z.v ∘ (1:G).val)
          (δ₁/(1+‖v‖^2)) := by
        intro i
        simp only [Subgroup.coe_one,Equiv.Perm.one_apply,Function.comp_apply,base,sub_self,norm_zero]
        exact mul_nonneg (div_nonneg hδ₁.le (by positivity)) (slack_pos (s n).z.neg i).le
      have hB := (hP.bound v ⟨hv,hV⟩ 1 _ ht).2
      rw [hBase v ⟨hv,hV⟩,norm_mul] at hB
      simp only [padding,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at hB
      change ‖(U n).indicator (A n) v‖*Sample.padding false v ≤ _
      rw [Set.indicator_of_mem hV]
      have hpos : 1 ≤ 1+‖v‖^2 := le_add_of_nonneg_right (sq_nonneg _)
      exact hB.trans (div_le_div_of_nonneg_left hC (by positivity)
        (pow_le_pow_right₀ hpos (by omega)))
    · change ‖(U n).indicator (A n) v‖*Sample.padding false v ≤ _
      rw [Set.indicator_of_notMem hV,norm_zero,zero_mul]
      positivity
  have hgInt : ∀ᶠ n in atTop, Integrable (g n) := by
    filter_upwards [hP,hBase] with n hp hb
    have hm : Measurable (fun v => A n v*padding (v 0)) := by
      refine (hAmeas n).mul ?_
      unfold padding
      fun_prop
    rw [show g n = taylorCorrection (s n) (ν n) G (R n) (fun v _ => A n v*padding (v 0)) from
      primary_eq_taylor _ _ _ _ _ _ (fun _ _ => rfl)]
    refine integrable_taylor_of_bound _ _ _ _ _ hm hC (fun v hv => ?_)
    rw [← hb v hv]
    exact hp.base_bound hδ₁.le hC hv
  have heInt : ∀ᶠ n in atTop, Integrable (e n) := by
    filter_upwards [hF] with n hf
    exact integrable_taylor_of_bound _ _ _ _ _ (hFmeas n) hf.2.2.1
      (fun v hv => hf.2.2.2.base_bound hf.1.le hf.2.2.1 hv)
  have hfInt : ∀ᶠ n in atTop, Integrable (f n) := by
    filter_upwards [hν₀] with n hn
    exact actualKernelAt_integrable _ _ (hn.2 0) _ _ _ _ _
  have hcInt : ∀ᶠ n in atTop, Integrable (g n+e n) := by
    filter_upwards [hgInt,heInt] with n hg he
    exact hg.add he
  let ε₁ (n : ℕ) := keptErrorSize (s n) B C₁
  let e₂ (n : ℕ) := taylorErrorSize r (ε₂ n)
  have hε₁ : Tendsto ε₁ atTop (𝓝 0) := by
    have ht := ((hProfile.stepsize_zero hr).const_mul (C₁*(wallDegree r:ℝ))).mul_const
      (phaseCost^wallDegree r)
    simpa only [ε₁,keptErrorSize,mul_zero,zero_mul] using ht
  have he₂ : Tendsto (fun n => e₂ n/δ₂ n^wallDegree r) atTop (𝓝 0) := by
    have ht := hε₂.mul_const (phaseCost^wallDegree r*singletonCost^(r+2))
    rw [zero_mul] at ht
    refine ht.congr fun n => ?_
    unfold e₂ taylorErrorSize
    ring
  have hW₁ : ∀ᶠ n in atTop, 0 ≤ ε₁ n ∧
      Nonempty (WallControlAt (s n) (ν n) (g n-principalKernelAt (s n) (ν n) B (A₀ n)) δ₁ (ε₁ n)) := by
    filter_upwards [hBase,hP,hν₀,hShell,hClose,hInside,hSubset] with n hb hP hν hSlack hClose hi hdisk
    have hK := primary_wallControl (s n) (ν n) B G (R n) (P n) (A n) δ₁ C hC
      hν.1 hν.2 (fun i => (hSlack.2 i).2) (fun i => (hSlack.2 i).1)
      (fun σ i hi => hProfile.fixes hr σ hi) hClose hb hP.relabel hi (hdisk δ₁ hδ₁.le hδ₁') hP.bound
    have hst := (s n).stepsize_nonneg B
    have hPhase := phaseCost_pos
    have hSingleton := singletonCost_pos
    refine ⟨?_,⟨hK⟩⟩
    unfold ε₁ keptErrorSize C₁
    positivity
  have hW₂ : ∀ᶠ n in atTop, 0 < δ₂ n ∧ δ₂ n ≤ 1 ∧ 0 ≤ e₂ n ∧
      Nonempty (WallControlAt (s n) (ν n) ((g n+e n)-g n) (δ₂ n) (e₂ n)) := by
    filter_upwards [hF,hν₀,hShell,hClose,hInside,hSubset] with n hF hν hSlack hClose hi hdisk
    obtain ⟨hδ,hδ',hε,hF⟩ := hF
    have hK := taylor_wallControl (s n) (ν n) G (R n) (F n) (δ₂ n) (ε₂ n) hε
      hν.1 hν.2 (fun i => (hSlack.2 i).2) (fun i => (hSlack.2 i).1)
      (fun i j hij h => hClose i j hij (h.trans hδ')) hF.relabel hi
      (hdisk (δ₂ n) hδ.le (hδ'.trans hδ₁')) hF.bound
    have hPhase := phaseCost_pos
    have hSingleton := singletonCost_pos
    refine ⟨hδ,hδ'.trans hδ₁'',?_,?_⟩
    · unfold e₂ taylorErrorSize
      positivity
    · rw [add_sub_cancel_left]
      exact ⟨hK⟩
  have hExt : Tendsto (fun n => ∫ v, f n v-(g n+e n) v) atTop (𝓝 0) := by
    have h := hOuter.add hTail
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [hfInt,hgInt,heInt] with n hf hg he
    have hCut := hf.indicator (hU n)
    change (∫ v, (f n-(U n).indicator (f n)) v) +
      (∫ v, ((U n).indicator (f n)-g n-e n) v) = (∫ v, (f n-(g n+e n)) v)
    have hOne := hf.sub hCut
    have hTwo := (hCut.sub hg).sub he
    calc
      _ = ∫ v, (f n-(U n).indicator (f n)) v + ((U n).indicator (f n)-g n-e n) v :=
        (integral_add hOne hTwo).symm
      _ = _ := by
        congr 1
        funext v
        simp only [Pi.sub_apply,Pi.add_apply]
        ring
  exact integral_limit_of_two_errors hProfile hr hNear.radius_ratio hν₀ hs A₀ g (fun n => g n+e n) f Q
    hA₀m hgInt hcInt hfInt hA₀ ⟨C,hC,hQ⟩ hδ₁ hδ₁'' ε₁ hε₁ hW₁ δ₂ e₂ he₂ hW₂ hExt

end
end Foulkes.FixedScale.Transition.EmptyLocal
