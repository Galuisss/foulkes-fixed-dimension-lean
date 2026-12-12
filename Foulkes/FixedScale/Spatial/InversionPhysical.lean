import Foulkes.FixedScale.Spatial.InversionEuler
import Foulkes.FixedScale.LargeBox.Centered

namespace Foulkes.FixedScale.Spatial

open Finset Foulkes.Finite MvPolynomial Real MeasureTheory
open LargeBox (Phases cube angles)
open Parts (P)
open Transition.Box (complexEuler atomRadius)
noncomputable section

local instance : Fact (0 < (2:ℝ)*π) := ⟨mul_pos (by norm_num) pi_pos⟩

variable {r : ℕ}

private def spatialNumerator (r : ℕ) : P (r+2) :=
  (∏ i : Fin (r+2), (1-X i))*stripAlternant (weightStaircase (r+2))

private def tailNumerator (r : ℕ) : P (r+2) :=
  rename Fin.succ (stripAlternant (weightStaircase (r+1)))

private theorem eval_spatialNumerator (Y : Fin (r+2) → ℂ) :
    (spatialNumerator r).eval₂ (Int.castRingHom ℂ) Y =
      inversionWeyl true Y*inversionSingletons true Y := by
  simp only [spatialNumerator,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_prod,MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_one,MvPolynomial.eval₂_X,eval₂_weylAlternant_eq_vandermonde]
  unfold inversionWeyl inversionSingletons
  simp [mul_comm]

private theorem eval_tailNumerator (Y : Fin (r+2) → ℂ) :
    (tailNumerator r).eval₂ (Int.castRingHom ℂ) Y =
      inversionWeyl false Y*inversionSingletons false Y := by
  rw [tailNumerator,MvPolynomial.eval₂_rename,eval₂_weylAlternant_eq_vandermonde]
  unfold inversionWeyl inversionSingletons
  simp only [Bool.false_eq_true,false_or,ite_false,mul_one]
  conv_rhs => rw [Fin.prod_univ_succ]
  simp only [ne_self_iff_false,ite_false,prod_const_one,one_mul]
  apply prod_congr rfl
  intro i _
  rw [Fin.Ioi_succ,prod_map]
  apply prod_congr rfl
  intro j _
  simp

namespace Sample

variable (x : Sample r)

def inversionContour (joint : Bool) (ψ : ℝ) (φ : Fin (r+2) → ℝ) : ℂ :=
  complexEuler (parts (r+2) x.d 2) x.u (Saddle.pad x.z.v) ψ (Saddle.pad φ) *
    inversionWeyl joint (x.inversionPoint φ) * inversionSingletons joint (x.inversionPoint φ) *
    Complex.exp (-(Complex.I*((((if joint then (x.n:ℝ)*ψ else 0)+
      ∑ i, (x.L i:ℝ)*φ i):ℝ):ℂ)))

private theorem exp_atom_weights (α : ↥(parts (r+2) x.d 2)) :
    exp (logAt α.val x.u x.z.v) = exp x.u * ∏ i, x.inversionRadius i ^ part α.val i := by
  simpa only [zero_add,pow_one,inversionRadius] using logAt_exp α.val x.u x.z.v 0

private theorem inversion_admissible (α : ↥(parts (r+2) x.d 2)) :
    ‖(exp x.u:ℂ)‖*(∏ i, ‖(x.inversionRadius i:ℂ)‖^part α.val i) < 1 := by
  have h (i) : 0 < x.inversionRadius i := exp_pos _
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos x.u),abs_of_pos (h _)]
  rw [← x.exp_atom_weights]
  exact exp_lt_one_iff.mpr (logAt_neg x.z.count x.z.neg (nonsingleton _ _ _ α.property))

private theorem fourier_one_real (ψ : ℝ) :
    fourier 1 (ψ:Angle) = Complex.exp (Complex.I*(ψ:ℂ)) := by
  simpa [angularPoint] using (angularPoint_coe (fun _ : Unit => (1:ℂ)) (fun _ => ψ) ())

private theorem eval_atom (ψ : ℝ) (φ : Fin (r+2) → ℝ) (α : ↥(parts (r+2) x.d 2)) :
    (exp x.u:ℂ)*inversionWeight (x.inversionPoint φ) α*fourier 1 (ψ:Angle) =
      (atomRadius x.u (Saddle.pad x.z.v) α.val:ℂ) *
        Complex.exp (Complex.I*(affineColorLog α.val ψ (Saddle.pad φ):ℂ)) := by
  rw [atomRadius,pad_logAt,pad_logAt,x.exp_atom_weights,fourier_one_real,
    Complex.ofReal_mul,Complex.ofReal_prod]
  simp only [inversionWeight,inversionPoint,mul_pow,prod_mul_distrib,Complex.ofReal_pow]
  have he : (∏ i, Complex.exp (Complex.I*(φ i:ℂ))^part α.val i) *
      Complex.exp (Complex.I*(ψ:ℂ)) = Complex.exp (Complex.I*(logAt α.val ψ φ:ℂ)) := by
    simp_rw [← Complex.exp_nat_mul,← Complex.exp_sum,← Complex.exp_add]
    congr 1
    simp only [logAt,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
      mul_add,mul_sum]
    rw [add_comm]
    congr 1
    exact sum_congr rfl (fun i _ => by ring)
  rw [← he]
  ring

private theorem angularEuler_point (ψ : ℝ) (φ : Fin (r+2) → ℝ) :
    angularEuler (fun α : ↥(parts (r+2) x.d 2) =>
      (exp x.u:ℂ)*inversionWeight (x.inversionPoint φ) α) (ψ:Angle) =
      complexEuler (parts (r+2) x.d 2) x.u (Saddle.pad x.z.v) ψ (Saddle.pad φ) := by
  simp only [angularEuler,complexEuler,x.eval_atom]
  exact prod_coe_sort (s:=parts (r+2) x.d 2) (f:=fun α : Atom (r+2) x.d =>
    (1-(atomRadius x.u (Saddle.pad x.z.v) α:ℂ)*
      Complex.exp (Complex.I*(affineColorLog α ψ (Saddle.pad φ):ℂ)))⁻¹)

private theorem inversionPoint_angles (φ : Fin (r+2) → ℝ) :
    angularPoint (fun i => (x.inversionRadius i:ℂ)) (angles φ) = x.inversionPoint φ :=
  funext (angularPoint_coe _ _)

private theorem exp_logRadius_eq (joint : Bool) :
    (exp (x.inversionLogRadius joint):ℂ) =
      (if joint then (exp x.u:ℂ)^x.n else 1) *
        ∏ i, (x.inversionRadius i:ℂ)^x.L i := by
  rw [inversionLogRadius,exp_add,exp_sum,Complex.ofReal_mul,Complex.ofReal_prod]
  simp only [exp_nat_mul,Complex.ofReal_pow,inversionRadius]
  cases joint
  · simp
  · simp only [ite_true,exp_nat_mul,Complex.ofReal_pow]

private theorem joint_contour (V : Phases r) :
    jointHaarIntegrand x.d x.n (spatialNumerator r) (stripExponent x.L)
      (fun i => (x.inversionRadius i:ℂ)) (exp x.u:ℂ) (angles V) =
      x.inversionContour true (V 0) (fun i => V i.succ) := by
  let φ : Fin (r+2) → ℝ := fun i => V i.succ
  change angularEuler (fun α : ↥(parts (r+2) x.d 2) =>
    (exp x.u:ℂ)*inversionWeight (angularPoint (fun i => (x.inversionRadius i:ℂ)) (angles φ)) α)
    (V 0:Angle) * fourier (-(x.n:ℤ)) (V 0:Angle) *
      (spatialNumerator r).eval₂ (Int.castRingHom ℂ)
        (angularPoint (fun i => (x.inversionRadius i:ℂ)) (angles φ)) *
      angularCharacter (fun i => -((stripExponent x.L) i:ℤ)) (angles φ) = _
  rw [x.inversionPoint_angles,x.angularEuler_point,eval_spatialNumerator,LargeBox.negative_phase]
  simp only [stripExponent_apply,LargeBox.negative_character,inversionContour,ite_true]
  have he : Complex.exp (-(Complex.I*((V 0*x.n:ℝ):ℂ))) *
      Complex.exp (-(Complex.I*((∑ i,φ i*x.L i:ℝ):ℂ))) =
      Complex.exp (-(Complex.I*((x.n*V 0+∑ i,(x.L i:ℝ)*φ i:ℝ):ℂ))) := by
    have hs : (∑ i,φ i*(x.L i:ℝ)) = ∑ i,(x.L i:ℝ)*φ i :=
      sum_congr rfl (fun i _ => mul_comm (φ i) (x.L i:ℝ))
    rw [hs]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← he]
  ring

private def spatialHaar (x : Sample r) (θ : Fin (r+2) → Angle) : ℂ :=
  (∏ α : ↥(parts (r+2) x.d 2), (1-inversionWeight
    (angularPoint (fun i => (x.inversionRadius i:ℂ)) θ) α)⁻¹) *
    (tailNumerator r).eval₂ (Int.castRingHom ℂ)
      (angularPoint (fun i => (x.inversionRadius i:ℂ)) θ) *
    angularCharacter (fun i => -(x.L i:ℤ)) θ

private theorem spatial_contour (hu : x.u = 0) (φ : Fin (r+2) → ℝ) :
    x.spatialHaar (angles φ) = x.inversionContour false 0 φ := by
  rw [spatialHaar,x.inversionPoint_angles,eval_tailNumerator,LargeBox.negative_character,
    inversionContour]
  have he := x.angularEuler_point 0 φ
  simp only [hu,exp_zero,Complex.ofReal_one,one_mul,angularEuler,AddCircle.coe_zero,
    fourier_eval_zero,mul_one] at he
  rw [he]
  simp only [Bool.false_eq_true,ite_false,zero_add,mul_assoc]
  have hs : (∑ i,φ i*(x.L i:ℝ)) = ∑ i,(x.L i:ℝ)*φ i :=
    sum_congr rfl (fun i _ => mul_comm (φ i) (x.L i:ℝ))
  rw [hs, congrArg (fun t => complexEuler (parts (r+2) x.d 2) t
    (Saddle.pad x.z.v) 0 (Saddle.pad φ)) hu]

theorem continuous_jointContour :
    Continuous (fun V : Phases r => x.inversionContour true (V 0) (fun i => V i.succ)) := by
  simp_rw [← x.joint_contour]
  exact (continuous_jointHaarIntegrand x.n (spatialNumerator r) (stripExponent x.L)
    (fun i => (x.inversionRadius i:ℂ)) (exp x.u:ℂ) x.inversion_admissible).comp
      (LargeBox.continuous_angles (r+3))

private theorem continuous_spatialHaar (hu : x.u = 0) : Continuous x.spatialHaar := by
  have ha (α : ↥(parts (r+2) x.d 2)) :
      (∏ i, ‖(x.inversionRadius i:ℂ)‖^part α.val i) < 1 := by
    simpa [hu] using x.inversion_admissible α
  have he : Continuous (fun θ : Fin (r+2) → Angle =>
    ∏ α : ↥(parts (r+2) x.d 2), (1-inversionWeight
      (angularPoint (fun i => (x.inversionRadius i:ℂ)) θ) α)⁻¹) := by
    have hh := continuous_inversionEuler (d:=x.d) (fun i => (x.inversionRadius i:ℂ)) (1:ℂ)
      (by simpa only [norm_one,one_mul] using ha)
    have hp : Continuous (fun θ : Fin (r+2) → Angle => ((0:Angle), θ)) :=
      continuous_const.prodMk continuous_id
    simpa only [Function.comp_def,angularEuler,one_mul,fourier_eval_zero,mul_one] using
      hh.comp hp
  exact (he.mul (continuous_angularEval _ _)).mul (angularCharacter_continuous _)

theorem continuous_spatialContour (hu : x.u = 0) :
    Continuous (x.inversionContour false 0) := by
  rw [show x.inversionContour false 0 = x.spatialHaar ∘ angles from
    funext fun φ => (x.spatial_contour hu φ).symm]
  exact (x.continuous_spatialHaar hu).comp (LargeBox.continuous_angles (r+2))

theorem layer_physical (q : Configuration r) (ρ : Fin (r+2) → ℕ)
    (hd : x.d = q.a) (hL : ∀ i, x.L i = ρ i+weightStaircase (r+2) i) :
    (∫ V in cube (r+3), x.inversionContour true (V 0) (fun i => V i.succ)) =
      ((2*π)^(r+3):ℝ) • ((Parts.layer q x.n ρ:ℂ)*(exp (x.inversionLogRadius true):ℂ)) := by
  have hf := continuous_jointHaarIntegrand x.n (spatialNumerator r) (stripExponent x.L)
    (fun i => (x.inversionRadius i:ℂ)) (exp x.u:ℂ) x.inversion_admissible
  have hh := layer_haar x.n (spatialNumerator r) (stripExponent x.L)
    (fun i => (x.inversionRadius i:ℂ)) (exp x.u:ℂ) x.inversion_admissible
  simp_rw [← x.joint_contour]
  rw [LargeBox.integral_cube _ hf,← hh,x.exp_logRadius_eq]
  simp only [ite_true,stripExponent_apply]
  congr 1
  rw [← mul_assoc]
  congr 1
  have hcoeff : (PowerSeries.coeff x.n (Parts.nonSingletons (r+2) x.d) * spatialNumerator r).coeff
      (stripExponent x.L) =
      ((∏ i : Fin (r+2), (1-X i)) * PowerSeries.coeff x.n (Parts.nonSingletons (r+2) q.a) *
        stripAlternant (weightStaircase (r+2))).coeff (stripExponent fun i => ρ i+weightStaircase (r+2) i) := by
    rw [spatialNumerator, hd, show x.L = _ from funext hL, ← mul_assoc,
      mul_comm (PowerSeries.coeff _ _)]
  rw [hcoeff,Parts.layer,Complex.ofReal_intCast]

set_option maxHeartbeats 600000 in
theorem shiftTerm_physical (q : Configuration r) (b : ℕ) (η : Fin (r+1) → ℕ)
    (hd : x.d = q.tailSize) (hu : x.u = 0)
    (hL : x.L = Fin.cons b (fun i => η i+weightStaircase (r+1) i))
    (hs : ∑ i, x.L i ≤ 2*x.d) :
    (∫ φ in cube (r+2), x.inversionContour false 0 φ) =
      ((2*π)^(r+2):ℝ) • ((Parts.shiftTerm q b η:ℂ)*(exp (x.inversionLogRadius false):ℂ)) := by
  have ha (α : ↥(parts (r+2) x.d 2)) :
      (∏ i, ‖(x.inversionRadius i:ℂ)‖^part α.val i) < 1 := by
    simpa [hu] using x.inversion_admissible α
  have hf := x.continuous_spatialHaar hu
  have hdeg : (stripExponent x.L).degree ≤ 2*x.d := by
    simpa only [Finsupp.degree_eq_sum,stripExponent_apply] using hs
  have hh := shift_haar (d:=x.d) (tailNumerator r) (stripExponent x.L)
    (fun i => (x.inversionRadius i:ℂ)) hdeg ha
  simp only [stripExponent_apply] at hh
  simp_rw [← x.spatial_contour hu]
  rw [LargeBox.integral_cube _ hf]
  change _ • (∫ θ, x.spatialHaar θ ∂angularHaar _) = _
  unfold spatialHaar
  rw [← hh,x.exp_logRadius_eq]
  simp only [Bool.false_eq_true,ite_false,one_mul]
  congr 2
  simp only [Parts.shiftTerm,Complex.ofReal_intCast,tailNumerator,hd,hL]

end Sample
end
end Foulkes.FixedScale.Spatial
