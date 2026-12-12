import Foulkes.Transition.EmptyOuter.Weight
import Foulkes.Transition.EmptyLocal.KeptWall
import Foulkes.Transition.EmptyLocal.TaylorWall

namespace Foulkes.FixedScale.Transition.EmptyOuter

open Equiv Finset Real MeasureTheory Spatial Spatial.Sample EmptyLocal Filter Topology
open LargeBox (Phases)
noncomputable section

variable {r : ℕ}

/-- The reference Jacobian and the two actual real denominators consume
only a fixed polynomial factor in an absolute contour error. -/
theorem integral_weighted_error_polynomial (x : Sample r) (ν : Fin (r+2) → ℝ)
    (hν : ∀ i, ν i < 0) {a D ω E : ℝ} (ha : 0 < a)
    (hd : (x.d:ℝ)+1 ≤ a^2) (hw : ∀ i, x.w i ≤ a^2)
    (hω : a^(-D) ≤ ω) (hL : a^(-D) ≤ leadingAt ν) (hE : 0 ≤ E)
    (U : Set (Phases r)) (hU : MeasurableSet U) (f : Phases r → ℂ)
    (h : ∀ V ∈ U ∩ x.inversionDomain false, ‖f V‖ ≤ E) :
    ‖∫ V in U, f V*weight x ν ω V‖ ≤
      E*(EmptyEndpoints.weylConstant r * inversionNormalization (r:=r) false) *
        a^(((3*(r+2):ℕ):ℝ)+2*D) := by
  have hD := rpow_pos_of_pos ha (-D)
  have hω₀ := hD.trans_le hω
  have hL₀ := hD.trans_le hL
  have hx (i : Fin (r+2)) : x.z.lengths i ≤ a^3 := by
    have hm := (div_le_self (x.z.weight_pos i).le (width_ge x.z.neg i)).trans (hw i)
    have hM := (sqrt_le_sqrt hm).trans_eq (sqrt_sq ha.le)
    unfold Saddle.lengths
    exact (mul_le_mul ((x.z.width_le i).trans hd) hM (sqrt_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hprod : (∏ i, x.z.sizes false i) ≤ a^(3*(r+2)) := by
    rw [Fin.prod_univ_succ]
    change (1:ℝ)*(∏ i, x.z.lengths i) ≤ _
    rw [one_mul]
    have hh := prod_le_prod₀ (s:=univ) (fun i _ => (x.z.lengths_pos i).le) (fun i _ => hx i)
    simpa only [prod_const,card_univ,Fintype.card_fin,← pow_mul] using hh
  have hdet : (a^(3*(r+2)))⁻¹ ≤ (x.z.scale false).det := by
    rw [x.z.scale_det]
    exact inv_anti₀ (prod_pos fun i _ => x.z.sizes_pos _ _) hprod
  let p := ((3*(r+2):ℕ):ℝ)+2*D
  have hden : a^(-p) ≤ (x.z.scale false).det*(ω*leadingAt ν) := by
    have hh := mul_le_mul hdet (mul_le_mul hω hL hD.le hω₀.le) (mul_nonneg hD.le hD.le)
      (x.z.scale_pos false).le
    rw [← rpow_natCast,← rpow_neg ha.le,← rpow_add ha,← rpow_add ha] at hh
    simpa only [show -(↑(3*(r+2):ℕ):ℝ)+(-D+ -D) = -p by unfold p; ring] using hh
  have hh := integral_weighted_error_le x ν hν hω₀ hL₀ hE U hU f h
  have hn : 0 ≤ EmptyEndpoints.weylConstant r * inversionNormalization (r:=r) false := by
    unfold EmptyEndpoints.weylConstant
    exact mul_nonneg (by positivity) (inversionNormalization_pos false).le
  refine hh.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hn
    (rpow_pos_of_pos ha _) hden) hE).trans_eq ?_)
  rw [rpow_neg ha.le,div_inv_eq_mul]
  simp only [p,mul_assoc]

theorem central_error_eq_weighted (x : Sample r) (ν : Fin (r+2) → ℝ)
    (q : Configuration r) (J : ℕ) (t S ω : ℝ)
    (G : Subgroup (Perm (Fin (r+2)))) (R : ℝ)
    (A F₀ : Phases r → ℂ) (F : ChamberAmplitude r)
    (hF : ∀ V ∈ x.inversionDomain false ∩ centralDomain x G R,
      F V (base ν) = F₀ V * EmptyLocal.padding (V 0)) :
    (fun V =>
      (centralDomain x G R).indicator (actualKernelAt x ν q J t S ω) V -
      (centralDomain x G R).indicator (fullPrimaryKernelAt x ν A) V -
      taylorCorrection x ν G R F V) =
    (centralDomain x G R).indicator
      (fun V => (actualAmplitudeAt x ν q J t S ω V - A V - F₀ V)*weight x ν 1 V) := by
  funext V
  let U := centralDomain x G R
  change U.indicator _ V-U.indicator _ V-taylorCorrection x ν G R F V = U.indicator _ V
  by_cases hu : V ∈ U
  · rw [Set.indicator_of_mem hu,Set.indicator_of_mem hu,Set.indicator_of_mem hu]
    rw [actualKernelAt_apply,fullPrimaryKernelAt,taylorCorrection,weight_apply]
    by_cases hv : V ∈ x.inversionDomain false
    · have ht : V ∈ x.inversionDomain false ∩ centralDomain x G R := ⟨hv,hu⟩
      simp only [Set.indicator_of_mem hv,Set.indicator_of_mem ht,
        hF V ht,singletonRatioAt,chamberSingletonRatio,Sample.padding,Bool.false_eq_true,ite_false,
        EmptyLocal.padding,angularWeyl,leadingAt,one_mul,Complex.ofReal_mul]
      have he : leg (x.phi false V) (base ν) = mixedPoint ν (x.phi false V) := by
        funext i
        simp only [leg,base,LargeBox.Saddle.chord,mixedPoint,Complex.ofReal_exp]
      rw [he]
      ring
    · rw [Set.indicator_of_notMem hv,Set.indicator_of_notMem hv,Set.indicator_of_notMem hv,
        Set.indicator_of_notMem (fun h => hv h.1)]
      simp
  · rw [Set.indicator_of_notMem hu,Set.indicator_of_notMem hu,Set.indicator_of_notMem hu,
      taylorCorrection,Set.indicator_of_notMem (fun h => hu h.2)]
    simp

/-- Apply the polynomial error bound to the actual primary and Taylor
kernels, whose common angular factors have already been inserted. -/
theorem integral_central_error_le (x : Sample r) (ν : Fin (r+2) → ℝ) (hν : ∀ i, ν i < 0)
    (q : Configuration r) (J : ℕ) (t S ω : ℝ)
    (G : Subgroup (Perm (Fin (r+2)))) (R : ℝ)
    (A F₀ : Phases r → ℂ) (F : ChamberAmplitude r)
    (hF : ∀ V ∈ x.inversionDomain false ∩ centralDomain x G R,
      F V (base ν) = F₀ V * EmptyLocal.padding (V 0))
    {a D E : ℝ} (ha : 0 < a) (hd : (x.d:ℝ)+1 ≤ a^2) (hw : ∀ i, x.w i ≤ a^2)
    (hD : a^(-D) ≤ 1) (hL : a^(-D) ≤ leadingAt ν) (hE : 0 ≤ E)
    (h : ∀ V ∈ x.inversionDomain false ∩ centralDomain x G R,
      ‖actualAmplitudeAt x ν q J t S ω V - A V - F₀ V‖ ≤ E) :
    ‖∫ V,
      (centralDomain x G R).indicator (actualKernelAt x ν q J t S ω) V -
      (centralDomain x G R).indicator (fullPrimaryKernelAt x ν A) V -
      taylorCorrection x ν G R F V‖ ≤
      E*(EmptyEndpoints.weylConstant r * inversionNormalization (r:=r) false) *
        a^(((3*(r+2):ℕ):ℝ)+2*D) := by
  have hU := (centralDomain_closed x G R).measurableSet
  rw [central_error_eq_weighted x ν q J t S ω G R A F₀ F hF,integral_indicator hU]
  exact integral_weighted_error_polynomial x ν hν ha hd hw hD hL hE _ hU _ fun V hV =>
    h V ⟨hV.2,hV.1⟩

theorem integral_central_error_tendsto_zero (x : ℕ → Sample r) (ν : ℕ → Fin (r+2) → ℝ)
    (q : CaseSequence r) (J : ℕ → ℕ) (t S ω R : ℕ → ℝ)
    (G : Subgroup (Perm (Fin (r+2)))) (A F₀ : ℕ → Phases r → ℂ)
    (F : ℕ → ChamberAmplitude r) {D N : ℝ} (hN : ((3*(r+2):ℕ):ℝ)+2*D < N)
    (ha : Tendsto (fun n => ((q n).a:ℝ)) atTop atTop)
    (h : ∀ᶠ n in atTop,
      (∀ i, ν n i < 0) ∧ ((x n).d:ℝ)+1 ≤ ((q n).a:ℝ)^2 ∧
      (∀ i, (x n).w i ≤ ((q n).a:ℝ)^2) ∧ ((q n).a:ℝ)^(-D) ≤ 1 ∧
      ((q n).a:ℝ)^(-D) ≤ leadingAt (ν n) ∧
      ∀ V ∈ (x n).inversionDomain false ∩ centralDomain (x n) G (R n),
        F n V (base (ν n)) = F₀ n V * EmptyLocal.padding (V 0) ∧
        ‖actualAmplitudeAt (x n) (ν n) (q n) (J n) (t n) (S n) (ω n) V -
          A n V - F₀ n V‖ ≤ ((q n).a:ℝ)^(-N)) :
    Tendsto (fun n => ∫ V,
      (centralDomain (x n) G (R n)).indicator
        (actualKernelAt (x n) (ν n) (q n) (J n) (t n) (S n) (ω n)) V -
      (centralDomain (x n) G (R n)).indicator (fullPrimaryKernelAt (x n) (ν n) (A n)) V -
      taylorCorrection (x n) (ν n) G (R n) (F n) V) atTop (𝓝 0) := by
  let p := ((3*(r+2):ℕ):ℝ)+2*D
  let C := EmptyEndpoints.weylConstant r * inversionNormalization (r:=r) false
  have hlim : Tendsto (fun n => C*((q n).a:ℝ)^(-(N-p))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hN)).comp ha).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [h] with n hn
  obtain ⟨hv,hd,hw,hD,hL,he⟩ := hn
  have hap := (q n).a_pos
  refine (integral_central_error_le (x n) (ν n) hv (q n) (J n) (t n) (S n) (ω n)
    G (R n) (A n) (F₀ n) (F n) (fun V hV => (he V hV).1) hap hd hw hD hL
    (rpow_nonneg hap.le _) (fun V hV => (he V hV).2)).trans_eq ?_
  change ((q n).a:ℝ)^(-N)*C*((q n).a:ℝ)^p = _
  rw [mul_comm (((q n).a:ℝ)^(-N)) C,mul_assoc,← rpow_add hap]
  congr 2
  ring

end
end Foulkes.FixedScale.Transition.EmptyOuter
