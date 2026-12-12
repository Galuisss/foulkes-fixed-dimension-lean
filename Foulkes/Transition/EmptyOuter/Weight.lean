import Foulkes.Transition.EmptyOuter.Insertion
import Foulkes.Transition.EmptyLocal.Outer
import Foulkes.Transition.EmptyOrder.Geometry
import Foulkes.Transition.EmptyEndpoints.Finite

namespace Foulkes.FixedScale.Transition.EmptyOuter

open Finset Real Spatial Spatial.Sample MeasureTheory EmptyLocal
open LargeBox (Phases cube)
noncomputable section

variable {r : ℕ}

def angularWeyl (ν φ : Fin (r+2) → ℝ) : ℂ :=
  inversionWeyl true (mixedPoint ν φ) * inversionSingletons true (mixedPoint ν φ)

theorem leadingAt_power_lower (q : Configuration r) (ν : Fin (r+2) → ℝ)
    (hbase : 2*((q.b:ℝ)+2) ≤ (q.a:ℝ)^2)
    (hgap : ∀ i j, i < j → 1/(2*((q.b:ℝ)+2))^(3*r+15) ≤ exp (ν i)-exp (ν j))
    (hpole : ∀ i, 1/(2*((q.b:ℝ)+2)) ≤ 1-exp (ν i)) :
    let N := (3*r+15)*(r+2)*(r+2)+(r+2)
    (q.a:ℝ)^(-(2*(N:ℝ))) ≤ leadingAt ν := by
  dsimp only
  rw [rpow_def_of_pos q.a_pos]
  refine le_trans ?_ (EmptyOrder.real_weyl_a_polynomial q ν hbase hgap hpole)
  exact exp_le_exp.mpr (le_of_eq (by ring))

theorem norm_angularWeyl_le (ν φ : Fin (r+2) → ℝ) (hν : ∀ i, ν i < 0) :
    ‖angularWeyl ν φ‖ ≤ EmptyEndpoints.weylConstant r := by
  let y := mixedPoint ν φ
  have hy (i : Fin (r+2)) : ‖y i‖ ≤ 1 := (norm_mixedPoint ν φ i).trans_le (exp_le_one_iff.mpr (hν i).le)
  have hP (i j : Fin (r+2)) : ‖y i-y j‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith only [hy i,hy j])
  have hS (i : Fin (r+2)) : ‖1-y i‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [hy i])
  unfold angularWeyl inversionWeyl inversionSingletons EmptyEndpoints.weylConstant
  simp only [true_or,ite_true,norm_mul,norm_prod,pow_add]
  have hOne (i : Fin (r+2)) :
      ∏ j ∈ Ioi i, ‖y i-y j‖ ≤ (2:ℝ)^(r+2) := by
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hP i j)).trans ?_
    rw [prod_const]
    exact pow_le_pow_right₀ (by norm_num) (by simpa only [Fintype.card_fin] using card_le_univ (Ioi i))
  have hW := prod_le_prod₀ (s:=univ) (fun i _ => prod_nonneg (fun _ _ => norm_nonneg _))
    (fun i _ => hOne i)
  have hS' := prod_le_prod₀ (s:=univ) (fun i _ => norm_nonneg (1-y i)) (fun i _ => hS i)
  rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,← pow_two] at hW
  rw [prod_const,card_univ,Fintype.card_fin] at hS'
  rw [← pow_add (2:ℝ) r 2,mul_comm ((2:ℝ)^(r+2))]
  exact mul_le_mul hW hS' (prod_nonneg (fun _ _ => norm_nonneg _)) (by positivity)

def weight (x : Sample r) (ν : Fin (r+2) → ℝ) (ω : ℝ) : Phases r → ℂ :=
  scaledContourWith x ω (leadingAt ν) (angularWeyl ν)

theorem weight_apply (x : Sample r) (ν : Fin (r+2) → ℝ) (ω : ℝ) (V : Phases r) :
    weight x ν ω V = (x.inversionDomain false).indicator (fun V =>
      padding (V 0)*angularWeyl ν (x.phi false V)/((ω*leadingAt ν:ℝ):ℂ)) V := by
  have h0 : x.z.scale false V 0 = V 0 := by
    rw [x.z.scale_eval,Spatial.Saddle.sizes,Fin.cons_zero,Spatial.Saddle.countSize]
    simp
  have hm : x.phi false V ∈ cube (r+2) ↔ V ∈ x.inversionDomain false := by
    simp only [inversionDomain,Set.mem_ofPred_eq,psi,Spatial.Saddle.countPhase,
      ite_false,Bool.false_eq_true]
    exact ⟨fun h => ⟨⟨neg_lt_zero.mpr pi_pos,pi_pos.le⟩,h⟩,And.right⟩
  unfold weight scaledContourWith paddedContour
  change padding (x.z.scale false V 0)* (cube (r+2)).indicator _ (x.phi false V) / _ = _
  rw [h0]
  by_cases hV : V ∈ x.inversionDomain false
  · rw [Set.indicator_of_mem hV,Set.indicator_of_mem (hm.mpr hV)]
  · rw [Set.indicator_of_notMem hV,Set.indicator_of_notMem (fun h => hV (hm.mp h)),mul_zero,zero_div]

theorem norm_weight_integral_le (x : Sample r) (ν : Fin (r+2) → ℝ) (hν : ∀ i, ν i < 0)
    {ω : ℝ} (hω : 0 < ω) (hL : 0 < leadingAt ν) :
    Integrable (weight x ν ω) ∧
    (∫ V, ‖weight x ν ω V‖) ≤
      EmptyEndpoints.weylConstant r * inversionNormalization (r:=r) false /
        ((x.z.scale false).det*(ω*leadingAt ν)) := by
  let F (φ : Fin (r+2) → ℝ) : ℂ := (‖angularWeyl ν φ‖:ℝ)
  have hy (i : Fin (r+2)) : Continuous (fun φ => mixedPoint ν φ i) :=
    continuous_const.mul (by fun_prop)
  have hW : Continuous (angularWeyl ν) := by
    unfold angularWeyl inversionWeyl inversionSingletons
    simp only [true_or,ite_true]
    exact (continuous_finsetProd _ fun i _ => continuous_finsetProd _
      fun j _ => (hy i).sub (hy j)).mul (continuous_finsetProd _ fun i _ => continuous_const.sub (hy i))
  have hC : Continuous F := Complex.continuous_ofReal.comp hW.norm
  have hOn (f : (Fin (r+2) → ℝ) → ℂ) (hf : Continuous f) : IntegrableOn f (cube (r+2)) := by
    refine hf.continuousOn.integrableOn_Icc.mono_set (t:=Set.Icc
      (fun _ : Fin (r+2) => -π) (fun _ => π)) ?_
    intro V hV
    exact ⟨fun i => (hV i (Set.mem_univ _)).1.le,fun i => (hV i (Set.mem_univ _)).2⟩
  have hF := hOn F hC
  have hρ (V : Phases r) : scaledContourWith x ω (leadingAt ν) F V = (‖weight x ν ω V‖:ℂ) := by
    unfold weight scaledContourWith paddedContour
    let φ := fun i : Fin (r+2) => x.z.scale false V i.succ
    change padding _ * (cube (r+2)).indicator F φ / _ =
      (‖padding _ * (cube (r+2)).indicator (angularWeyl ν) φ / _‖:ℂ)
    by_cases hφ : φ ∈ cube (r+2)
    · rw [Set.indicator_of_mem hφ,Set.indicator_of_mem hφ,norm_div,norm_mul]
      simp only [F,padding,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hω,
        abs_of_pos hL,abs_of_pos (exp_pos _),Complex.ofReal_mul,Complex.ofReal_div]
    · simp only [Set.indicator_of_notMem hφ,mul_zero,zero_div,norm_zero,Complex.ofReal_zero]
  have hh := norm_integral_scaledContourWith_le x hω hL F hF (fun φ _ => by
    simpa [F] using norm_angularWeyl_le ν φ hν)
  simp only [hρ,integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs] at hh
  rw [abs_of_nonneg (integral_nonneg (f:=fun V => ‖weight x ν ω V‖) fun _ => norm_nonneg _)] at hh
  exact ⟨integrable_scaledContourWith x ω (leadingAt ν) (hOn _ hW),hh⟩

/-- Absolute Taylor errors may be integrated against the complete actual
Weyl ratio, auxiliary Gaussian, and inverse insertion. -/
theorem integral_weighted_error_le (x : Sample r) (ν : Fin (r+2) → ℝ) (hν : ∀ i, ν i < 0)
    {ω E : ℝ} (hω : 0 < ω) (hL : 0 < leadingAt ν) (hE : 0 ≤ E)
    (U : Set (Phases r)) (hU : MeasurableSet U) (f : Phases r → ℂ)
    (h : ∀ V ∈ U ∩ x.inversionDomain false, ‖f V‖ ≤ E) :
    ‖∫ V in U, f V*weight x ν ω V‖ ≤
      E*(EmptyEndpoints.weylConstant r * inversionNormalization (r:=r) false /
        ((x.z.scale false).det*(ω*leadingAt ν))) := by
  obtain ⟨hi,hw⟩ := norm_weight_integral_le x ν hν hω hL
  rw [← integral_indicator hU]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hh (V : Phases r) : ‖U.indicator (fun V => f V*weight x ν ω V) V‖ ≤ E*‖weight x ν ω V‖ := by
    by_cases hV : V ∈ U
    · rw [Set.indicator_of_mem hV,norm_mul]
      by_cases hd : V ∈ x.inversionDomain false
      · exact mul_le_mul_of_nonneg_right (h V ⟨hV,hd⟩) (norm_nonneg _)
      · rw [weight_apply,Set.indicator_of_notMem hd,norm_zero,mul_zero,mul_zero]
    · rw [Set.indicator_of_notMem hV,norm_zero]
      exact mul_nonneg hE (norm_nonneg _)
  by_cases hI : Integrable (fun V => ‖U.indicator (fun V => f V*weight x ν ω V) V‖)
  · refine (integral_mono hI (hi.norm.const_mul E) hh).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hw hE
  · rw [integral_undef hI]
    unfold EmptyEndpoints.weylConstant
    exact mul_nonneg hE (div_nonneg (mul_nonneg (by positivity) (inversionNormalization_pos false).le)
      (mul_nonneg (x.z.scale_pos false).le (mul_nonneg hω.le hL.le)))

end
end Foulkes.FixedScale.Transition.EmptyOuter
