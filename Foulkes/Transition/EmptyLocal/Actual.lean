import Foulkes.Transition.EmptyLocal.SpatialInversion
import Foulkes.Transition.EmptyAngularKernel

namespace Foulkes.FixedScale.Transition.EmptyLocal

open Finset Foulkes.Finite MvPolynomial Real Spatial Spatial.Sample MeasureTheory CountCurve
open LargeBox (Phases cube angles)
open scoped Classical
noncomputable section

local instance : Fact (0 < (2:ℝ)*π) := ⟨mul_pos (by norm_num) pi_pos⟩

variable {r : ℕ}

def angularDerivativeAt (x : Sample r) (ν : Fin (r+2) → ℝ) (q : Configuration r) (J : ℕ) (t : ℝ)
    (θ : Fin (r+2) → Angle) : ℂ :=
  let y := angularPoint (fun i => (exp (ν i):ℂ)) θ
  negativeDerivativeKernel q J t y * inversionWeyl true y * inversionSingletons true y *
    angularCharacter (fun i => -(x.L i:ℤ)) θ

private theorem radius_admissible (ν : Fin (r+2) → ℝ) (hν : ν 0 < 0) :
    ‖((exp (ν 0)):ℂ)‖ < 1 := by
  rw [Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
  exact exp_lt_one_iff.mpr hν

theorem angularDerivativeAt_continuous (x : Sample r) (ν : Fin (r+2) → ℝ) (hν : ν 0 < 0)
    (q : Configuration r) (J : ℕ) (t : ℝ) :
    Continuous (angularDerivativeAt x ν q J t) := by
  let y := angularPoint (fun i => (exp (ν i):ℂ))
  have hy (i : Fin (r+2)) : Continuous (fun θ => y θ i) :=
    continuous_const.mul ((fourier 1).continuous.comp (continuous_apply i))
  have hD := negativeDerivativeKernel_continuous q J t (fun i => (exp (ν i):ℂ))
    (radius_admissible ν hν)
  have hW : Continuous (fun θ => inversionWeyl true (y θ)) := by
    unfold inversionWeyl
    simp only [true_or,ite_true]
    exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => (hy i).sub (hy j)
  have hS : Continuous (fun θ => inversionSingletons true (y θ)) := by
    unfold inversionSingletons
    simp only [ite_true]
    exact continuous_finsetProd _ fun i _ => continuous_const.sub (hy i)
  exact ((hD.mul hW).mul hS).mul (angularCharacter_continuous _)

private theorem eval₂_realMap (p : MvPolynomial (Fin (r+2)) ℤ) (y : Fin (r+2) → ℂ) :
    (realMap r p).eval₂ Complex.ofRealHom y = p.eval₂ (Int.castRingHom ℂ) y := by
  unfold realMap
  rw [MvPolynomial.eval₂_map]
  congr 1


private theorem eval_fullWeyl (y : Fin (r+2) → ℂ) :
    ((realMap r (∏ i : Fin (r+2), (1-X i)))*realMap r (stripAlternant (weightStaircase (r+2)))).eval₂
      Complex.ofRealHom y = inversionWeyl true y * inversionSingletons true y := by
  rw [← map_mul,eval₂_realMap]
  simp only [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_prod,MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_one,MvPolynomial.eval₂_X,eval₂_weylAlternant_eq_vandermonde]
  unfold inversionWeyl inversionSingletons
  simp [mul_comm]

theorem integral_angularDerivativeAt (x : Sample r) (ν : Fin (r+2) → ℝ) (hν : ν 0 < 0) (q : Configuration r) (J : ℕ) (t : ℝ)
    (hL : ∀ i, x.L i = q.rows i.succ + weightStaircase (r+2) i) :
    (∫ θ, angularDerivativeAt x ν q J t θ ∂angularHaar (Fin (r+2))) =
      (-(deriv (curve q J) t)*exp (∑ i, (x.L i:ℝ)*ν i):ℝ) := by
  have h := negativeDerivative_mul_radius_eq_integral q J t
    (fun i => (exp (ν i):ℂ)) (radius_admissible ν hν)
  simp only [stripExponent_apply,eval_fullWeyl,← hL] at h
  have hR : (∏ i, (exp (ν i):ℂ)^x.L i) = (exp (∑ i, (x.L i:ℝ)*ν i):ℂ) := by
    rw [exp_sum,Complex.ofReal_prod]
    apply prod_congr rfl
    intro i _
    rw [exp_nat_mul,Complex.ofReal_pow]
  rw [hR,← Complex.ofReal_neg,← Complex.ofReal_mul] at h
  unfold angularDerivativeAt
  simpa only [mul_assoc] using h.symm

/-- The actual mixed-saddle radii specify the integration contour, while the
reference sample supplies the spatial scale. -/
def actualKernelAt (x : Sample r) (ν : Fin (r+2) → ℝ) (q : Configuration r)
    (J : ℕ) (t S ω : ℝ) : Phases r → ℂ :=
  scaledContourWith x (exp (S+∑ i, x.w i*ν i)*ω) (leadingAt ν) (angularDerivativeAt x ν q J t ∘ angles)

theorem actualKernelAt_integrable (x : Sample r) (ν : Fin (r+2) → ℝ) (hν : ν 0 < 0)
    (q : Configuration r) (J : ℕ) (t S ω : ℝ) :
    Integrable (actualKernelAt x ν q J t S ω) := by
  apply integrable_scaledContourWith
  have h := (angularDerivativeAt_continuous x ν hν q J t).comp (LargeBox.continuous_angles (r+2))
  refine h.continuousOn.integrableOn_Icc.mono_set (t := Set.Icc
    (fun _ : Fin (r+2) => -π) (fun _ => π)) ?_
  intro V hV
  exact ⟨fun i => (hV i (Set.mem_univ _)).1.le, fun i => (hV i (Set.mem_univ _)).2⟩

/-- The actual negative derivative equals its normalized mixed-saddle integral. -/
theorem neg_deriv_eq_actualKernelAt (x : Sample r) (ν : Fin (r+2) → ℝ)
    (hν : ν 0 < 0) (hLead : leadingAt ν ≠ 0)
    (q : Configuration r) (J : ℕ) (t S ω : ℝ)
    (hL : ∀ i, x.L i = q.rows i.succ + weightStaircase (r+2) i) (hω : ω ≠ 0) :
    -deriv (curve q J) t = spatialPrefactorAt x ν*exp S*ω*(∫ V, actualKernelAt x ν q J t S ω V).re :=
  coefficient_eq_scaledContourAt x ν hLead (angularDerivativeAt x ν q J t)
    (angularDerivativeAt_continuous x ν hν q J t) hω (integral_angularDerivativeAt x ν hν q J t hL)

abbrev actualKernel (x : Sample r) := actualKernelAt x x.z.v

theorem actualKernel_integrable (x : Sample r) (q : Configuration r) (J : ℕ) (t S ω : ℝ) :
    Integrable (actualKernel x q J t S ω) :=
  actualKernelAt_integrable x x.z.v (x.z.neg 0) q J t S ω

theorem neg_deriv_eq_actualKernel (x : Sample r) (q : Configuration r) (J : ℕ) (t S ω : ℝ)
    (hL : ∀ i, x.L i = q.rows i.succ + weightStaircase (r+2) i) (hω : ω ≠ 0) :
    -deriv (curve q J) t = spatialPrefactor x*exp S*ω*(∫ V, actualKernel x q J t S ω V).re :=
  coefficient_eq_scaledContour x (angularDerivativeAt x x.z.v q J t)
    (angularDerivativeAt_continuous x x.z.v (x.z.neg 0) q J t) hω
    (integral_angularDerivativeAt x x.z.v (x.z.neg 0) q J t hL)

def mixedPoint (ν φ : Fin (r+2) → ℝ) (i : Fin (r+2)) : ℂ :=
  (exp (ν i):ℂ)*Complex.exp (Complex.I*(φ i:ℂ))

def actualAmplitudeAt (x : Sample r) (ν : Fin (r+2) → ℝ) (q : Configuration r)
    (J : ℕ) (t S ω : ℝ) (v : Phases r) : ℂ :=
  negativeDerivativeKernel q J t (mixedPoint ν (x.phi false v)) *
    Complex.exp (-(Complex.I*((∑ i, (x.L i:ℝ)*x.phi false v i):ℝ))) /
      ((exp (S+∑ i, x.w i*ν i)*ω:ℝ):ℂ)

theorem actualKernelAt_apply (x : Sample r) (ν : Fin (r+2) → ℝ) (q : Configuration r)
    (J : ℕ) (t S ω : ℝ) (v : Phases r) :
    actualKernelAt x ν q J t S ω v = (x.inversionDomain false).indicator (fun v =>
      actualAmplitudeAt x ν q J t S ω v *
        (inversionWeyl true (mixedPoint ν (x.phi false v)) /
          (weylAt ν:ℂ)) *
        (inversionSingletons true (mixedPoint ν (x.phi false v)) /
          (singletonsAt ν:ℂ)) * padding (v 0)) v := by
  let φ := x.phi false v
  have h0 : x.z.scale false v 0 = v 0 := by
    rw [x.z.scale_eval,Spatial.Saddle.sizes,Fin.cons_zero,Spatial.Saddle.countSize]
    simp
  have hm : φ ∈ cube (r+2) ↔ v ∈ x.inversionDomain false := by
    simp only [φ,inversionDomain,Set.mem_ofPred_eq,psi,Spatial.Saddle.countPhase,
      ite_false,Bool.false_eq_true]
    exact ⟨fun h => ⟨⟨neg_lt_zero.mpr pi_pos,pi_pos.le⟩,h⟩,And.right⟩
  unfold actualKernelAt scaledContourWith paddedContour
  change padding (x.z.scale false v 0) * (cube (r+2)).indicator
    (angularDerivativeAt x ν q J t ∘ angles) φ / _ = _
  rw [h0]
  by_cases hv : v ∈ x.inversionDomain false
  · rw [Set.indicator_of_mem (hm.mpr hv),Set.indicator_of_mem hv]
    have hy : angularPoint (fun i => (exp (ν i):ℂ)) (angles φ) = mixedPoint ν φ :=
      funext (angularPoint_coe _ _)
    have hφ : (∑ i, φ i*(x.L i:ℝ)) = ∑ i, (x.L i:ℝ)*φ i :=
      sum_congr rfl (fun i _ => mul_comm _ _)
    simp only [Function.comp_apply,angularDerivativeAt,hy,LargeBox.negative_character,hφ,
      actualAmplitudeAt,leadingAt,padding,Complex.ofReal_mul]
    change _ = negativeDerivativeKernel q J t (mixedPoint ν φ) *
      Complex.exp (-(Complex.I*((∑ i, (x.L i:ℝ)*φ i):ℝ))) / _ * _ * _ * _
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · rw [Set.indicator_of_notMem (fun h => hv (hm.mp h)),Set.indicator_of_notMem hv,mul_zero,zero_div]

abbrev actualAmplitude (x : Sample r) := actualAmplitudeAt x x.z.v

theorem actualKernel_apply (x : Sample r) (q : Configuration r) (J : ℕ) (t S ω : ℝ) (v : Phases r) :
    actualKernel x q J t S ω v = (x.inversionDomain false).indicator (fun v =>
      actualAmplitude x q J t S ω v * x.inversionWeylRatio true (x.phi false v) *
        x.inversionSingletonRatio true (x.phi false v) * padding (v 0)) v :=
  actualKernelAt_apply x x.z.v q J t S ω v

end
end Foulkes.FixedScale.Transition.EmptyLocal
