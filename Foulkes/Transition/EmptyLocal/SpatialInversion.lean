import Foulkes.FixedScale.Spatial.Inversion
import Foulkes.FixedScale.Spatial.InversionBounds

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Foulkes.Finite Real Spatial MeasureTheory
open LargeBox (Phases cube angles)
open Spatial.Sample
open scoped Classical
noncomputable section

local instance : Fact (0 < (2:ℝ)*π) := ⟨mul_pos (by norm_num) pi_pos⟩

variable {r : ℕ}

/-- The auxiliary coordinate has unit Gaussian mass after its explicit normalization. -/
def padding (t : ℝ) : ℂ := (exp (-t^2):ℂ)

def paddedContour (F : (Fin (r+2) → ℝ) → ℂ) (V : Phases r) : ℂ :=
  padding (V 0) * (cube (r+2)).indicator F (fun i => V i.succ)

/-- Spatial contours are rescaled with no count Jacobian and the full spatial Weyl factor. -/
def scaledContourWith (x : Sample r) (N W : ℝ) (F : (Fin (r+2) → ℝ) → ℂ) (V : Phases r) : ℂ :=
  paddedContour F (x.z.scale false V) / ((N*W:ℝ):ℂ)

abbrev scaledContour (x : Sample r) (N : ℝ) := scaledContourWith x N (x.inversionLeading true)

private def prependEquiv (r : ℕ) : (ℝ × (Fin (r+2) → ℝ)) ≃ᵐ Phases r :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+3) => ℝ) 0).symm

private theorem prepend_preserving (r : ℕ) :
    MeasurePreserving (prependEquiv r) ((volume : Measure ℝ).prod volume) volume :=
  (volume_preserving_piFinSuccAbove (fun _ : Fin (r+3) => ℝ) 0).symm

private theorem prepend_eval (p : ℝ × (Fin (r+2) → ℝ)) :
    prependEquiv r p = Fin.cons p.1 p.2 := by
  rw [prependEquiv,MeasurableEquiv.piFinSuccAbove_symm_apply]
  change (Fin.insertNth (0 : Fin (r+3)) p.1 p.2 : Phases r) = Fin.cons p.1 p.2
  rw [Fin.insertNth_zero]
  simp

private theorem measurable_cube (k : ℕ) : MeasurableSet (cube k) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioc)

private theorem integrableOn_cube {k : ℕ} {f : (Fin k → ℝ) → ℂ} (hf : Continuous f) :
    IntegrableOn f (cube k) := by
  refine hf.continuousOn.integrableOn_Icc.mono_set (t := Set.Icc
    (fun _ : Fin k => -π) (fun _ => π)) ?_
  intro V hV
  exact ⟨fun i => (hV i (Set.mem_univ _)).1.le, fun i => (hV i (Set.mem_univ _)).2⟩

private theorem padding_integrable : Integrable padding := by
  have hh := integrable_cexp_neg_mul_sq (b:=(1:ℂ)) (by norm_num)
  change Integrable (fun t : ℝ => (exp (-t^2):ℂ))
  simpa only [neg_mul,one_mul,← Complex.ofReal_pow,← Complex.ofReal_neg,← Complex.ofReal_exp] using hh

private theorem integral_padding : (∫ t, padding t) = (√π:ℂ) := by
  change (∫ t : ℝ, (exp (-t^2):ℂ)) = (√π:ℂ)
  rw [integral_complex_ofReal]
  exact congrArg Complex.ofReal (by simpa only [neg_mul,one_mul,div_one] using integral_gaussian 1)

theorem integrable_paddedContour {F : (Fin (r+2) → ℝ) → ℂ} (hF : IntegrableOn F (cube (r+2))) :
    Integrable (paddedContour F) := by
  apply ((prepend_preserving r).integrable_comp_emb (prependEquiv r).measurableEmbedding).mp
  simpa only [Function.comp_def,prepend_eval,paddedContour,Fin.cons_zero,Fin.cons_succ] using
    padding_integrable.mul_prod (hF.integrable_indicator (measurable_cube _))

theorem integral_paddedContour (F : (Fin (r+2) → ℝ) → ℂ) :
    (∫ V, paddedContour F V) = (√π:ℂ) * ∫ φ in cube (r+2), F φ := by
  rw [← (prepend_preserving r).integral_comp' (paddedContour F)]
  simp only [prepend_eval,paddedContour,Fin.cons_zero,Fin.cons_succ]
  rw [integral_prod_mul,integral_padding,integral_indicator (measurable_cube _)]

theorem integrable_scaledContourWith (x : Sample r) (N W : ℝ)
    {F : (Fin (r+2) → ℝ) → ℂ} (hF : IntegrableOn F (cube (r+2))) :
    Integrable (scaledContourWith x N W F) := by
  let L := x.z.scale false
  have hL : L.det ≠ 0 := (x.z.scale_pos false).ne'
  have hm : Integrable (paddedContour F) (Measure.map L volume) := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL]
    exact (integrable_paddedContour hF).smul_measure ENNReal.ofReal_ne_top
  exact (hm.comp_aemeasurable L.continuous_of_finiteDimensional.measurable.aemeasurable).div_const _

theorem integral_scaledContourWith (x : Sample r) {N W : ℝ} (hN : N ≠ 0) (hW : W ≠ 0) (F : (Fin (r+2) → ℝ) → ℂ)
    (hF : IntegrableOn F (cube (r+2))) :
    (∫ V, paddedContour F V) = ((x.z.scale false).det * (N*W):ℝ) *
      ∫ V, scaledContourWith x N W F V := by
  have hd := x.z.scale_pos false
  have hh := LargeBox.anisotropic_integral (μ:=volume) hd.ne'
    (integrable_paddedContour hF).aestronglyMeasurable
  have h₁ : (∫ v, paddedContour F (x.z.scale false v)) =
      ((x.z.scale false).det:ℂ)⁻¹ * ∫ v, paddedContour F v := by
    simpa only [abs_of_pos (inv_pos.mpr hd),Complex.real_smul,Complex.ofReal_inv] using hh
  have hD : ((x.z.scale false).det:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hNW : ((N*W:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hN hW)
  change _ = _ * (∫ v, paddedContour F (x.z.scale false v) / _)
  rw [integral_div,h₁,Complex.ofReal_mul]
  field_simp

/-- The geometric factor left after putting the one-unit row shift in the exponent. -/
def spatialPrefactor (x : Sample r) : ℝ :=
  (∏ i, x.inversionRadius i) * x.inversionLeading true *
    (x.z.scale false).det / inversionNormalization (r:=r) false

theorem spatialPrefactor_pos (x : Sample r) : 0 < spatialPrefactor x := by
  have hR : 0 < ∏ i, x.inversionRadius i := prod_pos fun i _ => exp_pos _
  exact div_pos (mul_pos (mul_pos hR (x.inversionLeading_pos true)) (x.z.scale_pos false))
    (inversionNormalization_pos false)

private theorem positive_radius_product (x : Sample r) : (∏ i, x.inversionRadius i) =
    exp (∑ i, x.z.v i) := by rw [exp_sum]; rfl

def weylAt (ν : Fin (r+2) → ℝ) : ℝ := inversionWeyl true (fun i => exp (ν i))

theorem weylAt_pos {ν : Fin (r+2) → ℝ} (hν : StrictAnti ν) : 0 < weylAt ν := by
  unfold weylAt inversionWeyl
  simp only [true_or,ite_true]
  exact prod_pos fun i _ => prod_pos fun j hj => sub_pos.mpr (exp_lt_exp.mpr (hν (mem_Ioi.mp hj)))

def singletonsAt (ν : Fin (r+2) → ℝ) : ℝ := inversionSingletons true (fun i => exp (ν i))

theorem singletonsAt_pos {ν : Fin (r+2) → ℝ} (hν : ∀ i, ν i < 0) : 0 < singletonsAt ν := by
  change 0 < ∏ i, (1-exp (ν i))
  exact prod_pos fun i _ => sub_pos.mpr (exp_lt_one_iff.mpr (hν i))

def leadingAt (ν : Fin (r+2) → ℝ) : ℝ := weylAt ν * singletonsAt ν

theorem leadingAt_pos {ν : Fin (r+2) → ℝ} (hν : StrictAnti ν) (hn : ∀ i, ν i < 0) :
    0 < leadingAt ν := mul_pos (weylAt_pos hν) (singletonsAt_pos hn)

/-- The full Weyl and radius factors use the actual mixed saddle.
Only the Jacobian comes from the reference sample. -/
def spatialPrefactorAt (x : Sample r) (ν : Fin (r+2) → ℝ) : ℝ :=
  exp (∑ i, ν i) * leadingAt ν *
    (x.z.scale false).det / inversionNormalization (r:=r) false

theorem spatialPrefactorAt_pos (x : Sample r) {ν : Fin (r+2) → ℝ} (hν : StrictAnti ν) (hn : ∀ i, ν i < 0) :
    0 < spatialPrefactorAt x ν :=
  div_pos (mul_pos (mul_pos (exp_pos _) (leadingAt_pos hν hn)) (x.z.scale_pos false))
    (inversionNormalization_pos false)

/-- Undo pure spatial rescaling in the actual full Weyl extraction. -/
theorem coefficient_eq_scaledContourAt (x : Sample r) (ν : Fin (r+2) → ℝ)
    (hLead : leadingAt ν ≠ 0) (F : (Fin (r+2) → Angle) → ℂ)
    (hF : Continuous F) {y S ω : ℝ} (hω : ω ≠ 0)
    (h : (∫ θ, F θ ∂angularHaar (Fin (r+2))) =
      (y*exp (∑ i, (x.L i:ℝ)*ν i):ℝ)) :
    y = spatialPrefactorAt x ν * exp S * ω *
      (∫ V, scaledContourWith x (exp (S+∑ i, x.w i*ν i)*ω) (leadingAt ν) (F ∘ angles) V).re := by
  let N := exp (S+∑ i, x.w i*ν i)*ω
  have hN : N ≠ 0 := mul_ne_zero (exp_pos _).ne' hω
  have hInt := integral_scaledContourWith x hN hLead (F ∘ angles)
    (integrableOn_cube (hF.comp (LargeBox.continuous_angles _)))
  rw [integral_paddedContour] at hInt
  have hCube : (∫ φ in cube (r+2), (F ∘ angles) φ) =
      ((2*π)^(r+2):ℝ) • ∫ θ, F θ ∂angularHaar (Fin (r+2)) := LargeBox.integral_cube F hF
  rw [hCube,h] at hInt
  have hReal := congrArg Complex.re hInt
  simp only [Complex.real_smul,← Complex.ofReal_mul,Complex.re_ofReal_mul,Complex.ofReal_re] at hReal
  have hNorm : inversionNormalization (r:=r) false ≠ 0 := (inversionNormalization_pos false).ne'
  have hExp : exp (∑ i, (x.L i:ℝ)*ν i) ≠ 0 := (exp_pos _).ne'
  have hv : ∑ i, x.w i*ν i = (∑ i, (x.L i:ℝ)*ν i) + ∑ i, ν i := by
    simp only [Sample.w,add_mul,one_mul,sum_add_distrib]
  change y = spatialPrefactorAt x ν*exp S*ω*(∫ V, scaledContourWith x N (leadingAt ν) (F ∘ angles) V).re
  unfold spatialPrefactorAt
  let I := (∫ V, scaledContourWith x N (leadingAt ν) (F ∘ angles) V).re
  change √π * ((2*π)^(r+2) * (y*exp (∑ i, (x.L i:ℝ)*ν i))) =
    (x.z.scale false).det * (N*leadingAt ν)*I at hReal
  have hfactor : N = exp S*exp (∑ i, (x.L i:ℝ)*ν i)*exp (∑ i, ν i)*ω := by
    unfold N
    rw [hv,exp_add,exp_add]
    ring
  rw [hfactor] at hReal
  change y = ((exp (∑ i, ν i) * leadingAt ν *
    (x.z.scale false).det / ((2*π)^(r+2)*√π)) * exp S * ω * I)

  unfold inversionNormalization at hNorm
  simp only [Bool.false_eq_true,ite_false] at hNorm
  field_simp [hNorm]
  exact (mul_right_cancel₀ hExp (by linarith only [hReal]))

/-- Specialization to the reference sample's radii. -/
theorem coefficient_eq_scaledContour (x : Sample r) (F : (Fin (r+2) → Angle) → ℂ)
    (hF : Continuous F) {y S ω : ℝ} (hω : ω ≠ 0)
    (h : (∫ θ, F θ ∂angularHaar (Fin (r+2))) =
      (y*exp (∑ i, (x.L i:ℝ)*x.z.v i):ℝ)) :
    y = spatialPrefactor x * exp S * ω *
      (∫ V, scaledContour x (exp (S+∑ i, x.w i*x.z.v i)*ω) (F ∘ angles) V).re := by
  have he : leadingAt x.z.v = x.inversionLeading true := rfl
  simpa only [spatialPrefactorAt,spatialPrefactor,positive_radius_product,he] using
    coefficient_eq_scaledContourAt x x.z.v (by rw [he]; exact (x.inversionLeading_pos true).ne') F hF hω h

end
end Foulkes.FixedScale.Transition.EmptyLocal
