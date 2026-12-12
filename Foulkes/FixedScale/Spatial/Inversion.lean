import Foulkes.FixedScale.Spatial.InversionPhysical
import Foulkes.FixedScale.LargeBox.Laplace
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace Foulkes.FixedScale.Spatial.Sample

open Finset Real MeasureTheory Foulkes.Finite
open LargeBox (Phases cube)
open Transition.Box (phaseMean realEuler)
noncomputable section

variable {r : ℕ} (x : Sample r)

private theorem realEuler_eq : realEuler (parts (r+2) x.d 2) x.u (Saddle.pad x.z.v) =
    exp x.inversionPressure := by
  have hp : 0 < realEuler (parts (r+2) x.d 2) x.u (Saddle.pad x.z.v) :=
    prod_pos fun α hα => inv_pos.mpr (sub_pos.mpr (x.z.atom_lt α hα))
  rw [← exp_log hp,Transition.Box.log_realEuler x.z.atom_lt]
  simp only [Transition.Box.logPressure,inversionPressure,pressure,pad_logAt]

private theorem phaseMean_eq (ψ : ℝ) (φ : Fin (r+2) → ℝ) :
    phaseMean (parts (r+2) x.d 2) x.u (Saddle.pad x.z.v) ψ (Saddle.pad φ) =
      x.z.countMean*ψ+∑ i, x.w i*φ i := by
  let S := parts (r+2) x.d 2
  let f (α : Atom (r+2) x.d) := binaryDensity (logAt α x.u x.z.v)
  have h (α : Atom (r+2) x.d) :
      affineColorLog α ψ (Saddle.pad φ) * binaryDensity (affineColorLog α x.u (Saddle.pad x.z.v)) =
        ψ*f α + ∑ i, (part α i:ℝ)*f α*φ i := by
    rw [pad_logAt,pad_logAt,logAt,add_mul,sum_mul]
    congr 1
    exact sum_congr rfl (fun _ _ => by unfold f; ring)
  unfold phaseMean
  simp_rw [h]
  rw [sum_add_distrib,← mul_sum,sum_comm (s:=S)]
  have hs (i : Fin (r+2)) :
      (∑ α ∈ S, (part α i:ℝ)*f α*φ i) = x.w i*φ i := by
    rw [← sum_mul]
    exact congrArg (fun a : ℝ => a*φ i) (x.z.eqs i)
  simp_rw [hs]
  change ψ*x.z.countMean+_ = _
  rw [mul_comm ψ]

private def contourNormalizer (joint : Bool) :=
  exp x.inversionPressure*x.inversionLeading joint

private theorem contourNormalizer_pos (joint : Bool) : 0 < x.contourNormalizer joint :=
  mul_pos (exp_pos _) (x.inversionLeading_pos joint)

private theorem contour_scaled (joint : Bool) (V : Phases r) :
    x.inversionContour joint (x.psi joint V) (x.phi joint V) =
      (x.contourNormalizer joint:ℂ)*x.inversionIntegrand joint V := by
  let ψ := x.psi joint V
  let φ := x.phi joint V
  let mean := phaseMean (parts (r+2) x.d 2) x.u (Saddle.pad x.z.v) ψ (Saddle.pad φ)
  let target := (if joint then (x.n:ℝ)*ψ else 0)+∑ i,(x.L i:ℝ)*φ i
  have hphase : x.inversionPhase joint V-mean = -target := by
    unfold mean target inversionPhase
    rw [x.phaseMean_eq]
    simp only [w,add_mul,one_mul,sum_add_distrib]
    cases joint
    · simp only [Bool.false_eq_true,ite_false,zero_mul,zero_add]
      have hψ : ψ = 0 := rfl
      rw [hψ]
      ring
    · simp only [ite_true]
      ring
  have he : Complex.exp (-(Complex.I*(mean:ℂ))) *
      Complex.exp (Complex.I*(x.inversionPhase joint V:ℂ)) =
      Complex.exp (-(Complex.I*(target:ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    calc
      _ = Complex.I*((x.inversionPhase joint V-mean:ℝ):ℂ) := by push_cast; ring
      _ = _ := by rw [hphase,Complex.ofReal_neg,mul_neg]
  have hx : x.z.localLog joint V =
      Transition.Box.centeredLog (parts (r+2) x.d 2) x.u (Saddle.pad x.z.v) ψ (Saddle.pad φ) := rfl
  unfold inversionIntegrand inversionContour contourNormalizer inversionLeading
    inversionWeylRatio inversionSingletonRatio
  rw [hx,Transition.Box.exp_centeredLog x.z.atom_lt,x.realEuler_eq,Complex.ofReal_mul,Complex.ofReal_mul]
  change _ * Complex.exp (-(Complex.I*(target:ℂ))) = _
  rw [← he]
  have hE : (exp x.inversionPressure:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  have hW : ((inversionWeyl joint x.inversionRadius:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (x.inversionWeyl_pos joint).ne'
  have hS : ((inversionSingletons joint x.inversionRadius:ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (x.inversionSingletons_pos joint).ne'
  field_simp [hE,hW,hS]
  ring

private theorem measurable_cube (k : ℕ) : MeasurableSet (cube k) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioc)

private theorem integrableOn_cube {k : ℕ} {f : (Fin k → ℝ) → ℂ} (hf : Continuous f) :
    IntegrableOn f (cube k) := by
  have hh : IntegrableOn f (Set.Icc (fun _ : Fin k => -π) (fun _ => π)) :=
    hf.continuousOn.integrableOn_Icc
  refine hh.mono_set ?_
  intro V hV
  change V ∈ Set.univ.pi (fun _ : Fin k => Set.Ioc (-π) π) at hV
  exact ⟨fun i => (hV i (Set.mem_univ _)).1.le,fun i => (hV i (Set.mem_univ _)).2⟩

private def spatialCut (x : Sample r) : (Fin (r+2) → ℝ) → ℂ :=
  (cube (r+2)).indicator (x.inversionContour false 0)

private def gaussian (a : ℝ) : ℂ := (exp (-a^2):ℂ)

private def physicalKernel (joint : Bool) : Phases r → ℂ :=
  if joint then (cube (r+3)).indicator
    (fun V => x.inversionContour true (V 0) (fun i => V i.succ))
  else fun V => gaussian (V 0)*x.spatialCut (fun i => V i.succ)

private def prependEquiv (r : ℕ) : (ℝ × (Fin (r+2) → ℝ)) ≃ᵐ Phases r :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+3) => ℝ) 0).symm

private theorem prepend_preserving (r : ℕ) :
    MeasurePreserving (prependEquiv r) ((MeasureTheory.volume : Measure ℝ).prod MeasureTheory.volume)
      MeasureTheory.volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (r+3) => ℝ) 0).symm

private theorem prepend_eval (p : ℝ × (Fin (r+2) → ℝ)) :
    prependEquiv r p = Fin.cons p.1 p.2 := by
  rw [prependEquiv,MeasurableEquiv.piFinSuccAbove_symm_apply]
  change (Fin.insertNth (0 : Fin (r+3)) p.1 p.2 : Phases r) = Fin.cons p.1 p.2
  rw [Fin.insertNth_zero]
  simp

private theorem gaussian_integrable : Integrable gaussian := by
  have hh := integrable_cexp_neg_mul_sq (b:=(1:ℂ)) (by norm_num)
  change Integrable (fun t : ℝ => (exp (-t^2):ℂ))
  simpa only [neg_mul,one_mul,← Complex.ofReal_pow,← Complex.ofReal_neg,← Complex.ofReal_exp] using hh

private theorem gaussian_integral : ∫ t, gaussian t = (√π:ℂ) := by
  change (∫ t : ℝ, (exp (-t^2):ℂ)) = (√π:ℂ)
  rw [integral_complex_ofReal]
  exact congrArg Complex.ofReal (by simpa only [neg_mul,one_mul,div_one] using integral_gaussian 1)

private theorem physicalKernel_integrable (joint : Bool) (hu : joint = false → x.u = 0) :
    Integrable (x.physicalKernel joint) := by
  cases joint with
  | true =>
    exact (integrableOn_cube x.continuous_jointContour).integrable_indicator (measurable_cube _)
  | false =>
    have hf : Integrable x.spatialCut :=
      (integrableOn_cube (x.continuous_spatialContour (hu rfl))).integrable_indicator (measurable_cube _)
    apply ((prepend_preserving r).integrable_comp_emb (prependEquiv r).measurableEmbedding).mp
    simpa only [Function.comp_def,prepend_eval,physicalKernel,ite_false,Bool.false_eq_true,
      Fin.cons_zero,Fin.cons_succ] using gaussian_integrable.mul_prod hf

private theorem physicalKernel_scaled (joint : Bool) (V : Phases r) :
    x.physicalKernel joint (x.z.scale joint V) =
      (x.contourNormalizer joint:ℂ)*x.inversionKernel joint V := by
  have he (y : Phases r) : y ∈ cube (r+3) ↔
      y 0 ∈ Set.Ioc (-π) π ∧ (fun i => y i.succ) ∈ cube (r+2) := by
    simp only [cube,Set.mem_pi,Set.mem_univ,forall_const,Fin.forall_fin_succ]
  cases joint with
  | true =>
    have hmem : (x.z.scale true V) ∈ cube (r+3) ↔ V ∈ x.inversionDomain true := he _
    by_cases h : V ∈ x.inversionDomain true
    · rw [physicalKernel,ite_eq_left rfl,Set.indicator_of_mem (hmem.mpr h),
        inversionKernel,Set.indicator_of_mem h,ite_eq_left rfl,mul_one]
      exact x.contour_scaled true V
    · rw [physicalKernel,ite_eq_left rfl,Set.indicator_of_notMem (fun hh => h (hmem.mp hh)),
        inversionKernel,Set.indicator_of_notMem h,mul_zero]
  | false =>
    have h0 : x.z.scale false V 0 = V 0 := by
      rw [x.z.scale_eval,Saddle.sizes,Fin.cons_zero,Saddle.countSize]
      simp
    have hmem : x.phi false V ∈ cube (r+2) ↔ V ∈ x.inversionDomain false := by
      simp only [inversionDomain,Set.mem_ofPred_eq,psi,Saddle.countPhase,ite_false,Bool.false_eq_true]
      have hp : (0:ℝ) ∈ Set.Ioc (-π) π := ⟨neg_lt_zero.mpr pi_pos,pi_pos.le⟩
      exact ⟨fun h => ⟨hp,h⟩,And.right⟩
    change gaussian (x.z.scale false V 0)*x.spatialCut (x.phi false V) = _
    rw [h0]
    by_cases h : V ∈ x.inversionDomain false
    · rw [spatialCut,Set.indicator_of_mem (hmem.mpr h),inversionKernel,Set.indicator_of_mem h,
        ite_eq_right Bool.false_ne_true]
      have hh := x.contour_scaled false V
      change x.inversionContour false 0 (x.phi false V) = _ at hh
      rw [hh,gaussian]
      ring
    · rw [spatialCut,Set.indicator_of_notMem (fun hh => h (hmem.mp hh)),inversionKernel,
        Set.indicator_of_notMem h,mul_zero,mul_zero]

theorem integrable_inversionKernel (joint : Bool) (hu : joint = false → x.u = 0) :
    Integrable (x.inversionKernel joint) := by
  let L := x.z.scale joint
  have hL : L.det ≠ 0 := (x.z.scale_pos joint).ne'
  have hm : Integrable (x.physicalKernel joint) (Measure.map L MeasureTheory.volume) := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar MeasureTheory.volume hL]
    exact (x.physicalKernel_integrable joint hu).smul_measure ENNReal.ofReal_ne_top
  have hi := hm.comp_aemeasurable (L.continuous_of_finiteDimensional.measurable.aemeasurable
    (μ:=MeasureTheory.volume))
  have hh : (x.physicalKernel joint ∘ L) =
      fun V => (x.contourNormalizer joint:ℂ)*x.inversionKernel joint V :=
    funext (x.physicalKernel_scaled joint)
  rw [hh] at hi
  have hn := Complex.ofReal_ne_zero.mpr (x.contourNormalizer_pos joint).ne'
  simpa only [← mul_assoc,inv_mul_cancel₀ hn,one_mul] using
    hi.const_mul ((x.contourNormalizer joint:ℂ)⁻¹)

private theorem integral_scaled (joint : Bool) (hu : joint = false → x.u = 0) :
    (∫ V, x.physicalKernel joint V) =
      ((x.z.scale joint).det:ℂ)*(x.contourNormalizer joint:ℂ) * ∫ V, x.inversionKernel joint V := by
  have hd := x.z.scale_pos joint
  have hh := LargeBox.anisotropic_integral (μ:=MeasureTheory.volume) hd.ne'
    (x.physicalKernel_integrable joint hu).aestronglyMeasurable
  simp_rw [x.physicalKernel_scaled,integral_const_mul,
    abs_of_pos (inv_pos.mpr hd),Complex.real_smul,Complex.ofReal_inv] at hh
  have hn : ((x.z.scale joint).det:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have he := congrArg (fun v : ℂ => ((x.z.scale joint).det:ℂ)*v) hh
  calc
    _ = ((x.z.scale joint).det:ℂ) *
        (((x.z.scale joint).det:ℂ)⁻¹ * (∫ V, x.physicalKernel joint V)) := by
      rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]
    _ = _ := he.symm.trans (by ring)

private theorem integral_physical_joint : (∫ V, x.physicalKernel true V) =
    ∫ V in cube (r+3), x.inversionContour true (V 0) (fun i => V i.succ) := by
  rw [physicalKernel,ite_eq_left rfl,integral_indicator (measurable_cube _)]

private theorem integral_physical_spatial : (∫ V, x.physicalKernel false V) =
    (√π:ℂ)*(∫ φ in cube (r+2), x.inversionContour false 0 φ) := by
  rw [← (prepend_preserving r).integral_comp' (x.physicalKernel false)]
  simp only [prepend_eval,physicalKernel,Bool.false_eq_true,ite_false,Fin.cons_zero,Fin.cons_succ]
  rw [integral_prod_mul,gaussian_integral,spatialCut,integral_indicator (measurable_cube _)]

private theorem coefficient_of_integral (joint : Bool) (hu : joint = false → x.u = 0)
    (y : ℝ) (h : (∫ V, x.physicalKernel joint V) =
      (inversionNormalization (r:=r) joint:ℂ)*(y:ℂ)*(exp (x.inversionLogRadius joint):ℂ)) :
    y = x.inversionPrefactor joint*(∫ V, x.inversionKernel joint V).re := by
  rw [x.integral_scaled joint hu] at h
  have hh := congrArg Complex.re h
  simp only [← Complex.ofReal_mul,Complex.re_ofReal_mul,Complex.ofReal_re] at hh
  have hn := (inversionNormalization_pos (r:=r) joint).ne'
  have he := (exp_pos (x.inversionLogRadius joint)).ne'
  unfold inversionPrefactor contourNormalizer at *
  rw [exp_sub]
  field_simp
  nlinarith only [hh]

/-- Exact joint count and spatial inversion for a signed layer. -/
theorem layer_eq_fourier (q : Configuration r) (ρ : Fin (r+2) → ℕ)
    (hd : x.d = q.a) (hL : ∀ i, x.L i = ρ i+weightStaircase (r+2) i) :
    Parts.layer q x.n ρ = x.inversionPrefactor true*(∫ V, x.inversionKernel true V).re := by
  refine x.coefficient_of_integral true (fun h => by cases h) _ ?_
  rw [x.integral_physical_joint,x.layer_physical q ρ hd hL,inversionNormalization,ite_eq_left rfl,
    Complex.real_smul,mul_assoc]

/-- Exact purely spatial inversion with a free Gaussian count coordinate. -/
theorem shiftTerm_eq_fourier (q : Configuration r) (b : ℕ) (η : Fin (r+1) → ℕ)
    (hd : x.d = q.tailSize) (hu : x.u = 0)
    (hL : x.L = Fin.cons b (fun i => η i+weightStaircase (r+1) i))
    (hs : ∑ i, x.L i ≤ 2*x.d) :
    Parts.shiftTerm q b η = x.inversionPrefactor false*(∫ V, x.inversionKernel false V).re := by
  refine x.coefficient_of_integral false (fun _ => hu) _ ?_
  rw [x.integral_physical_spatial,x.shiftTerm_physical q b η hd hu hL hs,
    inversionNormalization,ite_eq_right Bool.false_ne_true,Complex.real_smul,Complex.ofReal_mul]
  ring

end
end Foulkes.FixedScale.Spatial.Sample
