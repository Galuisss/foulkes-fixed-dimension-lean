import Foulkes.Transition.EmptyOuter.Amplitude
import Foulkes.Transition.EmptyOuter.Damping
import Foulkes.Transition.EmptyOuter.Weight
import Foulkes.Transition.EmptyLocal.CentralDomain

namespace Foulkes.FixedScale.Transition.EmptyOuter

open Real Filter Topology MeasureTheory Spatial Spatial.Sample EmptyLocal
open LargeBox (Phases)
noncomputable section

variable {r : ℕ}

theorem norm_actualKernelAt_le (q : Configuration r) (x : Sample r) {J : ℕ}
    (hJ : J ≤ q.a) (ha : x.d ≤ q.a) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (z : EmptyCountStationary q t (J:ℝ) x.w)
    (c : Fin (r+2) → ℝ) (hc : ∀ i, |c i| ≤ 1/2) (hz : z.w = referenceChart x.z.v c)
    {T κ P ω M : ℝ} (hT : -T ≤ z.xi) (hκ : 0 < κ) (hAnchor : κ ≤ exp (-1/2)*exp (x.z.v 1))
    (hP : ∀ i, width z.w i ≤ P) (hω : 0 < ω) (hL : 0 < leadingAt z.w)
    (hw : 2^(r+3) < x.w 0) (hm : -M ≤ x.u) (N : ℕ) (V : Phases r) :
    ‖actualKernelAt x z.w q J t (EmptyEndpoints.action q x.w z.w z.s t) ω V‖ ≤
      (insertionMass q J P * EmptyEndpoints.weylConstant r *
        paddedColorConstant r M (rate r T κ) N / (ω*leadingAt z.w)) / (1+‖V‖^2)^N := by
  have hP₀ : 0 ≤ P := (zero_le_one.trans (width_ge z.neg 0)).trans (hP 0)
  have hI := insertionMass_nonneg q J hP₀
  have hK := paddedColorConstant_pos r M (rate_pos r T κ) N
  rw [actualKernelAt_apply]
  by_cases hV : V ∈ x.inversionDomain false
  · rw [Set.indicator_of_mem hV]
    rw [mul_assoc (actualAmplitudeAt _ _ _ _ _ _ _ _),mul_assoc (actualAmplitudeAt _ _ _ _ _ _ _ _),
      div_mul_div_comm]
    change ‖actualAmplitudeAt x z.w q J t (EmptyEndpoints.action q x.w z.w z.s t) ω V *
      (angularWeyl z.w (x.phi false V)/((weylAt z.w:ℂ)*(singletonsAt z.w:ℂ)) * EmptyLocal.padding (V 0))‖ ≤ _
    rw [← Complex.ofReal_mul,← leadingAt,norm_mul,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hL,EmptyLocal.padding,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    have hA := norm_actualAmplitudeAt_le q x hJ ha ht z c hc hz hT hκ hAnchor hP hω V hV
    have hW := norm_angularWeyl_le z.w (x.phi false V) z.neg
    have hE := padded_color_decay x hw hm (rate_pos r T κ) N V hV
    calc
      _ ≤ (insertionMass q J P/ω * exp (-(rate r T κ*spatialPenalty x (x.phi false V)))) *
          (EmptyEndpoints.weylConstant r/leadingAt z.w * exp (-(V 0)^2)) :=
        mul_le_mul hA (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hW hL.le) (exp_pos _).le)
          (by positivity) (mul_nonneg (div_nonneg hI hω.le) (exp_pos _).le)
      _ = (insertionMass q J P*EmptyEndpoints.weylConstant r/(ω*leadingAt z.w)) *
          (exp (-(rate r T κ*spatialPenalty x (x.phi false V)))*exp (-(V 0)^2)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hE (by
        unfold EmptyEndpoints.weylConstant
        positivity)).trans_eq (by ring)
  · rw [Set.indicator_of_notMem hV,norm_zero]
    unfold EmptyEndpoints.weylConstant
    positivity

/-- On any measurable set outside a fixed scaled radius, each additional
power of angular decay gives an additional inverse power of that radius. -/
theorem norm_integral_outer_le (K : Phases r → ℂ) (U : Set (Phases r))
    {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) {l : ℕ} (hl : r+3 < 2*l) (m : ℕ)
    (hUm : MeasurableSet U) (hI : IntegrableOn K U)
    (hU : ∀ V ∈ U, R ≤ ‖V‖)
    (hK : ∀ V, ‖K V‖ ≤ B/(1+‖V‖^2)^(l+m)) :
    ‖∫ V in U, K V‖ ≤ (B/(1+R^2)^m) * ∫ V : Phases r, (1+‖V‖^2)^(-(l:ℝ)) := by
  have hi := (Saddle.integrable_polynomial_envelope (r:=r) 1 hl)
  simp only [one_mul] at hi
  have hp (V : Phases r) : (1+‖V‖^2)^(-(l:ℝ)) = ((1+‖V‖^2)^l)⁻¹ := by
    rw [rpow_neg (by positivity),rpow_natCast]
  have hb (V : Phases r) (hV : V ∈ U) :
      ‖K V‖ ≤ (B/(1+R^2)^m)*(1+‖V‖^2)^(-(l:ℝ)) := by
    have hq := pow_le_pow_left₀ (show 0 ≤ 1+R^2 by positivity)
      (add_le_add_right (pow_le_pow_left₀ hR (hU V hV) 2) 1) m
    calc
      _ ≤ B/(1+‖V‖^2)^(l+m) := hK V
      _ = (B/(1+‖V‖^2)^m)*((1+‖V‖^2)^l)⁻¹ := by
        rw [pow_add]
        ring
      _ ≤ _ := by
        rw [hp]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hB (by positivity) hq) (by positivity)
  refine (norm_integral_le_integral_norm _).trans ?_
  have hm := hi.const_mul (B/(1+R^2)^m)
  have hpos (V : Phases r) : 0 ≤ (B/(1+R^2)^m)*(1+‖V‖^2)^(-(l:ℝ)) := by positivity
  refine (setIntegral_mono_on hI.norm hm.integrableOn hUm hb).trans ?_
  rw [← integral_const_mul]
  exact setIntegral_le_integral hm (ae_of_all _ hpos)

end
end Foulkes.FixedScale.Transition.EmptyOuter
