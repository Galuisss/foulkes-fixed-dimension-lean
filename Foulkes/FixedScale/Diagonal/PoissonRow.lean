import Foulkes.FixedScale.LargeBox.Weyl
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Foulkes.FixedScale.Diagonal
open Finset Real Filter Topology MeasureTheory LargeBox
open LargeBox.Saddle (chord)
noncomputable section

local instance : Fact (0 < (2:ℝ)*π) := ⟨mul_pos (by norm_num) pi_pos⟩

def poissonEta (L : ℕ) : ℝ := (L:ℝ)+1

theorem poissonEta_pos (L : ℕ) : 0 < poissonEta L := by unfold poissonEta; positivity

def poissonArc (L : ℕ) : Set ℝ := Set.Icc (-π*√(poissonEta L)) (π*√(poissonEta L))

def poissonPoint (L : ℕ) (u : ℝ) : ℂ :=
  (poissonEta L:ℂ) * chord (u/√(poissonEta L))

def poissonRow (L : ℕ) : ℝ → ℂ :=
  (poissonArc L).indicator fun u => Complex.exp
    ((poissonEta L:ℂ) * (chord (u/√(poissonEta L))-1) - Complex.I * (L:ℂ) *
      (u/√(poissonEta L):ℝ))

def poissonRowMass (L : ℕ) : ℝ :=
  2*π*√(poissonEta L)*exp (-poissonEta L)*(poissonEta L)^L/L.factorial

theorem poissonRowMass_pos (L : ℕ) : 0 < poissonRowMass L := by
  have := poissonEta_pos L
  have := pi_pos
  unfold poissonRowMass
  positivity

theorem poissonMode_integrable (L k : ℕ) :
    Integrable (fun u => poissonRow L u*(poissonPoint L u)^k) := by
  let f (u : ℝ) := Complex.exp
    ((poissonEta L:ℂ) * (chord (u/√(poissonEta L))-1) - Complex.I*(L:ℂ) *
      (u/√(poissonEta L):ℝ)) * (poissonPoint L u)^k
  have hf : Continuous f := by unfold f poissonPoint chord; fun_prop
  have hi : IntegrableOn f (poissonArc L) := hf.continuousOn.integrableOn_compact isCompact_Icc
  have he (u : ℝ) : poissonRow L u*(poissonPoint L u)^k = (poissonArc L).indicator f u := by
    by_cases h : u ∈ poissonArc L <;> simp [poissonRow,h,f]
  simp_rw [he]
  exact (integrable_indicator_iff (show MeasurableSet (poissonArc L) from measurableSet_Icc)).2 hi

theorem fourier_angle_chord (m : ℤ) (u : ℝ) :
    fourier m (u : Angle) = chord ((m:ℝ)*u) := by
  rw [fourier_coe_apply,chord]
  congr 1
  push_cast
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

theorem scaled_angle_integral (f : Angle → ℂ) (hf : Continuous f) {s : ℝ} (hs : 0 < s) :
    (∫ u in Set.Icc (-π*s) (π*s), f ((u/s:ℝ) : Angle)) =
      ((2*π*s:ℝ):ℂ) * ∫ θ, f θ ∂AddCircle.haarAddCircle := by
  have hp : -π*s ≤ π*s := mul_le_mul_of_nonneg_right (by linarith only [pi_pos]) hs.le
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hp]
  simp_rw [div_eq_inv_mul]
  rw [intervalIntegral.integral_comp_mul_left (fun u : ℝ => f (u:Angle)) (inv_ne_zero hs.ne'),
    inv_inv,show s⁻¹*(-π*s) = -π by field_simp,
    show s⁻¹*(π*s) = π by field_simp,
    intervalIntegral.integral_of_le (by linarith only [pi_pos] : -π ≤ π)]
  have hmap := (AddCircle.measurePreserving_mk (2*π) (-π)).map_eq
  rw [show -π+2*π=π by ring] at hmap
  have hφ : Continuous (fun x : ℝ => (x:Angle)) := AddCircle.continuous_mk' _
  have hi := integral_map (μ:=volume.restrict (Set.Ioc (-π) π)) (f:=f)
    hφ.aemeasurable hf.aestronglyMeasurable
  change (∫ y, f y ∂(Measure.map (fun x : ℝ => (x:Angle)) (volume.restrict (Set.Ioc (-π) π)))) =
    ∫ x in Set.Ioc (-π) π, f (x:Angle) at hi
  rw [← hi,hmap,AddCircle.volume_eq_smul_haarAddCircle,integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith only [pi_pos])]
  simp only [Complex.real_smul,Complex.ofReal_mul]
  ring

theorem angular_poissonCoeff (η : ℝ) (hη : 0 ≤ η) (m : ℤ) :
    (∫ θ : Angle, Complex.exp ((η:ℂ)*fourier 1 θ) * fourier (-m) θ ∂AddCircle.haarAddCircle) =
      if 0 ≤ m then (η:ℂ)^m.toNat/(m.toNat.factorial:ℂ) else 0 := by
  let F (n : ℕ) (θ : Angle) : ℂ := ((η:ℂ)^n/(n.factorial:ℂ))*fourier ((n:ℤ)-m) θ
  have hF (n : ℕ) : Continuous (F n) := continuous_const.mul (fourier _).continuous
  have hconst (n : ℕ) (θ : Angle) : ‖F n θ‖ = η^n/(n.factorial:ℝ) := by
    unfold F
    rw [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hη,Complex.norm_natCast,
      fourier_apply,Circle.norm_coe,mul_one]
  have he (θ : Angle) :
      (∑' i, F i θ) = Complex.exp ((η:ℂ)*fourier 1 θ) * fourier (-m) θ := by
    have ht := (NormedSpace.expSeries_div_hasSum_exp ((η:ℂ)*fourier 1 θ)).mul_right (fourier (-m) θ)
    rw [← Complex.exp_eq_exp_ℂ] at ht
    apply HasSum.tsum_eq
    convert ht using 1
    funext i
    simp only [F,sub_eq_add_neg,fourier_add,← angularMonomial_pow,mul_pow,mul_div_assoc]
    ring
  simp_rw [← he]
  rw [← integral_tsum_of_summable_integral_norm (μ:=AddCircle.haarAddCircle)
    (fun i => Integrable.of_bound (hF i).aestronglyMeasurable _ (Eventually.of_forall fun θ => (hconst i θ).le)) ?_]
  · have heval (n : ℕ) :
        (∫ θ, F n θ ∂AddCircle.haarAddCircle) =
          if (n:ℤ) = m then (η:ℂ)^n/(n.factorial:ℂ) else 0 := by
      change (∫ θ : Angle, ((η:ℂ)^n/(n.factorial:ℂ))*fourier ((n:ℤ)-m) θ
        ∂AddCircle.haarAddCircle) = _
      rw [integral_const_mul,integral_angularMonomial]
      simp only [sub_eq_zero,mul_ite,mul_one,mul_zero]
    simp_rw [heval]
    by_cases hm : 0 ≤ m
    · rw [ite_eq_left hm,tsum_eq_single m.toNat,ite_eq_left (Int.toNat_of_nonneg hm)]
      intro n hn
      apply ite_eq_right
      intro hnm
      exact hn (by simpa using congrArg Int.toNat hnm)
    · rw [ite_eq_right hm]
      have hnon (n : ℕ) : (n:ℤ) ≠ m := fun h => hm (h ▸ Int.natCast_nonneg n)
      simp only [ite_eq_right (hnon _),tsum_zero]
  · simp_rw [hconst]
    simpa only [integral_const,probReal_univ,one_smul] using Real.summable_pow_div_factorial η

theorem poisson_mode_integral (L k : ℕ) :
    (∫ u, poissonRow L u*(poissonPoint L u)^k) =
      (poissonRowMass L:ℂ)*(L.descFactorial k:ℂ) := by
  let η := poissonEta L
  let s := √η
  let f (θ : Angle) := Complex.exp ((η:ℂ)*fourier 1 θ) * fourier ((k:ℤ)-(L:ℤ)) θ
  have hη := poissonEta_pos L
  have hs := sqrt_pos.mpr hη
  have hf : Continuous f := (Complex.continuous_exp.comp (continuous_const.mul (fourier _).continuous)).mul
    (fourier _).continuous
  have hfun (u : ℝ) : poissonRow L u*(poissonPoint L u)^k =
      (poissonArc L).indicator (fun t => (Complex.exp (-η)*((η:ℂ)^k))*f ((t/s:ℝ):Angle)) u := by
    by_cases h : u ∈ poissonArc L
    · rw [poissonRow,Set.indicator_of_mem h,Set.indicator_of_mem h]
      unfold f poissonPoint
      rw [show (k:ℤ)-(L:ℤ) = (k:ℤ)+ -(L:ℤ) by ring,
        fourier_add,← angularMonomial_pow,fourier_angle_chord,
        fourier_angle_chord,Int.cast_one,one_mul,mul_pow]
      have he : (η:ℂ)*(chord (u/s)-1)-Complex.I*(L:ℂ)*(u/s:ℝ) =
          -η + (η:ℂ)*chord (u/s) + Complex.I*(((-(L:ℤ)):ℝ)*(u/s):ℝ) := by
        push_cast
        ring
      rw [he,Complex.exp_add,Complex.exp_add]
      simp only [chord,Int.cast_neg,Int.cast_natCast]
      push_cast
      ring
    · simp [poissonRow,h]
  simp_rw [hfun]
  rw [integral_indicator (show MeasurableSet (poissonArc L) from measurableSet_Icc),integral_const_mul]
  change _ * (∫ u in Set.Icc (-π*s) (π*s), f ((u/s:ℝ):Angle)) = _
  rw [scaled_angle_integral f hf hs]
  have he : (k:ℤ)-(L:ℤ) = -((L:ℤ)-(k:ℤ)) := by ring
  simp only [f,he,angular_poissonCoeff η hη.le]
  by_cases hk : k ≤ L
  · have hk' : (0:ℤ) ≤ (L:ℤ)-(k:ℤ) := sub_nonneg.mpr (by exact_mod_cast hk)
    have hn : ((L:ℤ)-(k:ℤ)).toNat = L-k := by omega
    rw [ite_eq_left hk',hn]
    have hfac : (((L-k).factorial:ℕ):ℂ)*(L.descFactorial k:ℂ) = L.factorial := by
      exact_mod_cast Nat.factorial_mul_descFactorial hk
    have hpow : (η:ℂ)^k*(η:ℂ)^(L-k) = (η:ℂ)^L := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [poissonRowMass,Complex.ofReal_div]
    simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_ofNat,
      Complex.ofReal_exp,Complex.ofReal_neg]
    change Complex.exp (-η) * (η:ℂ)^k *
      (((2:ℂ)*(π:ℂ)*s)*((η:ℂ)^(L-k)/((L-k).factorial:ℂ))) =
      ((2:ℂ)*(π:ℂ)*s*Complex.exp (-η)*(η:ℂ)^L/(L.factorial:ℂ))*(L.descFactorial k:ℂ)
    rw [← hpow,← hfac]
    have hf1 : ((L-k).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (L-k)
    have hf2 : (L.descFactorial k:ℂ) ≠ 0 := by exact_mod_cast (Nat.descFactorial_pos.mpr hk).ne'
    field_simp
  · have hk' : ¬ (0:ℤ) ≤ (L:ℤ)-(k:ℤ) := by omega
    rw [ite_eq_right hk',mul_zero,mul_zero,Nat.descFactorial_of_lt (lt_of_not_ge hk),Nat.cast_zero,mul_zero]

end
end Foulkes.FixedScale.Diagonal
