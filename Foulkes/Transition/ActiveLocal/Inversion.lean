import Foulkes.FixedScale.Spatial.Inversion
import Foulkes.FixedScale.Spatial.Symmetrize

namespace Foulkes.FixedScale.Transition.ActiveLocal

open Finset Foulkes.Finite MvPolynomial Real MeasureTheory Spatial
open LargeBox (Phases cube angles)
open LargeBox.Saddle (chord)
open TailStability (firstRowPlethysm firstOne firstOne_plethysmWeight)
open Parts (P)
open scoped Classical
noncomputable section

local instance : Fact (0 < (2:ℝ)*π) := ⟨mul_pos (by norm_num) pi_pos⟩

variable {r k d : ℕ}

def atomWeight (Y : Fin k → ℂ) (α : Atom k d) : ℂ := ∏ i, Y i ^ part α i

private theorem eval_firstRowPlethysm (n : ℕ) (Y : Fin k → ℂ) :
    (firstRowPlethysm k d n).eval₂ (Int.castRingHom ℂ) Y =
      completeWeight (atomWeight (d:=d) Y) n := by
  rw [← firstOne_plethysmWeight]
  have he : (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) Y).comp (firstOne k).toRingHom =
      MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (Fin.cons 1 Y) := by
    apply MvPolynomial.ringHom_ext <;> simp [firstOne, Fin.forall_fin_succ]
  change ((MvPolynomial.eval₂Hom (Int.castRingHom ℂ) Y).comp (firstOne k).toRingHom) _ = _
  rw [he]
  change (plethysmWeight (k+1) d n).eval₂ (Int.castRingHom ℂ) (Fin.cons 1 Y) = _
  rw [eval_plethysmWeight_eq_complex_completeWeight]
  congr 1
  funext α
  simp [complexInnerWeight,atomWeight,part,Fin.prod_univ_succ]

private theorem norm_atomWeight (ρ : Fin k → ℂ) (θ : Fin k → Angle) (α : Atom k d) :
    ‖atomWeight (angularPoint ρ θ) α‖ = ∏ i, ‖ρ i‖ ^ part α i := by
  have h (t : Angle) : ‖fourier 1 t‖ = 1 := Circle.norm_coe _
  simp only [atomWeight,norm_prod,norm_pow,angularPoint,norm_mul,h,mul_one]

private def haarIntegrand (d n : ℕ) (B : P k) (L : Fin k →₀ ℕ) (ρ : Fin k → ℂ) (τ : ℂ)
    (θ : Fin (k+1) → Angle) : ℂ :=
  let Y := angularPoint ρ (fun i => θ i.succ)
  angularEuler (fun α : Atom k d => τ*atomWeight Y α) (θ 0) *
    fourier (-(n:ℤ)) (θ 0) * B.eval₂ (Int.castRingHom ℂ) Y *
    angularCharacter (fun i => -(L i:ℤ)) (fun i => θ i.succ)

private theorem continuous_haarIntegrand (n : ℕ) (B : P k) (L : Fin k →₀ ℕ)
    (ρ : Fin k → ℂ) (τ : ℂ) (hρ : ∀ α : Atom k d, ‖τ‖*(∏ i, ‖ρ i‖^part α i) < 1) :
    Continuous (haarIntegrand d n B L ρ τ) := by
  have hp (i : Fin k) :
      Continuous (fun θ : Fin (k+1) → Angle => angularPoint ρ (fun j => θ j.succ) i) :=
    continuous_const.mul ((fourier 1).continuous.comp (continuous_apply i.succ))
  have ht : Continuous (fun θ : Fin (k+1) → Angle => fun i : Fin k => θ i.succ) :=
    continuous_pi fun i => continuous_apply i.succ
  have hh : Continuous (fun θ : Fin (k+1) → Angle =>
      angularEuler (fun α : Atom k d => τ*atomWeight (angularPoint ρ (fun i => θ i.succ)) α)
        (θ 0)) := by
    unfold angularEuler
    apply continuous_finsetProd
    intro α _
    have he : Continuous (fun θ : Fin (k+1) → Angle =>
        τ*atomWeight (angularPoint ρ (fun i => θ i.succ)) α * fourier 1 (θ 0)) :=
      (continuous_const.mul (continuous_finsetProd _ (fun i _ => (hp i).pow _))).mul
        ((fourier 1).continuous.comp (continuous_apply 0))
    apply (continuous_const.sub he).inv₀
    intro θ
    have hn : ‖τ*atomWeight (angularPoint ρ (fun i => θ i.succ)) α * fourier 1 (θ 0)‖ < 1 := by
      have h : ‖fourier 1 (θ 0)‖ = 1 := Circle.norm_coe _
      simpa only [norm_mul,norm_atomWeight,h,mul_one] using hρ α
    exact sub_ne_zero.mpr (fun h => (by simpa only [← h,norm_one] using hn : (1:ℝ)<1).false)
  exact ((hh.mul ((fourier (-(n:ℤ))).continuous.comp (continuous_apply 0))).mul
    ((continuous_angularEval ρ B).comp ht)).mul ((angularCharacter_continuous _).comp ht)

private theorem firstRow_haar (n : ℕ) (B : P k) (L : Fin k →₀ ℕ)
    (ρ : Fin k → ℂ) (τ : ℂ) (hρ : ∀ α : Atom k d, ‖τ‖*(∏ i, ‖ρ i‖^part α i) < 1) :
    (↑((firstRowPlethysm k d n*B).coeff L):ℂ)*τ^n*(∏ i, ρ i^L i) =
      ∫ θ, haarIntegrand d n B L ρ τ θ ∂angularHaar (Fin (k+1)) := by
  let f := haarIntegrand d n B L ρ τ
  have hf := continuous_haarIntegrand n B L ρ τ hρ
  rw [angularHaar_integral_cons hf]
  have hc : Continuous (fun p : Angle × (Fin k → Angle) => f (Fin.cons p.1 p.2)) := by
    apply hf.comp
    exact continuous_pi (Fin.cases continuous_fst (fun i => (continuous_apply i).comp continuous_snd))
  let _ : IsFiniteMeasure (angularHaar (Fin k)) := by unfold angularHaar; infer_instance
  have hi : Integrable (fun p : Angle × (Fin k → Angle) => f (Fin.cons p.1 p.2))
      (AddCircle.haarAddCircle.prod (angularHaar (Fin k))) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_integral_swap hi]
  simp only [haarIntegrand,Fin.cons_zero,Fin.cons_succ,integral_mul_const]
  have hinner (θ : Fin k → Angle) :
      (∫ p : Angle, angularEuler (fun α : Atom k d =>
        τ*atomWeight (angularPoint ρ θ) α) p * fourier (-(n:ℤ)) p
        ∂AddCircle.haarAddCircle) =
          τ^n*(firstRowPlethysm k d n).eval₂ (Int.castRingHom ℂ) (angularPoint ρ θ) := by
    rw [← completeWeight_eq_integral_angularEuler, completeWeight_scale, eval_firstRowPlethysm]
    intro α
    rw [norm_mul,norm_atomWeight]
    exact hρ α
  simp_rw [hinner,mul_assoc,integral_const_mul]
  simp_rw [← mul_assoc (eval₂ _ _ (firstRowPlethysm k d n)), ← MvPolynomial.eval₂_mul,
    integral_eval₂_angularPoint_mul_character]
  simp only [Int.coe_castRingHom]
  ring

private def numerator (k : ℕ) : P k :=
  (∏ i : Fin k, (1-X i))*stripAlternant (weightStaircase k)

private theorem eval_numerator (Y : Fin (r+2) → ℂ) :
    (numerator (r+2)).eval₂ (Int.castRingHom ℂ) Y =
      inversionWeyl true Y*inversionSingletons true Y := by
  simp only [numerator,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_prod,MvPolynomial.eval₂_sub,
    MvPolynomial.eval₂_one,MvPolynomial.eval₂_X,eval₂_weylAlternant_eq_vandermonde]
  unfold inversionWeyl inversionSingletons
  simp [mul_comm]

variable (x : Sample r)

def fullContour (n b : ℕ) (V : Phases r) : ℂ :=
  haarIntegrand b n (numerator (r+2)) (stripExponent x.L)
    (fun i => (x.inversionRadius i:ℂ)) (exp x.u:ℂ) (angles V)

private theorem admissible (hu : x.u < 0) (α : Atom (r+2) d) :
    ‖(exp x.u:ℂ)‖*(∏ i, ‖(x.inversionRadius i:ℂ)‖^part α i) < 1 := by
  simp only [Sample.inversionRadius,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  refine (mul_le_of_le_one_right (exp_pos _).le (prod_le_one₀ (fun _ _ => by positivity)
    (fun i _ => pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (x.z.neg i).le)))).trans_lt
    (exp_lt_one_iff.mpr hu)

theorem continuous_fullContour (hu : x.u < 0) (n b : ℕ) : Continuous (fullContour x n b) :=
  (continuous_haarIntegrand n _ _ _ _ (admissible x hu)).comp (LargeBox.continuous_angles (r+3))

private theorem eval_atom (b : ℕ) (V : Phases r) (α : Atom (r+2) b) :
    (exp x.u:ℂ)*atomWeight (x.inversionPoint (fun i => V i.succ)) α*
      fourier 1 (V 0:Angle) =
      (exp (logAt α x.u x.z.v):ℂ) * chord (logAt α (V 0) (fun i => V i.succ)) := by
  have hf : fourier 1 (V 0:Angle) = chord (V 0) := by
    simpa [angularPoint,chord] using
      (angularPoint_coe (fun _ : Unit => (1:ℂ)) (fun _ => V 0) ())
  have h : exp (logAt α x.u x.z.v) = exp x.u * ∏ i, x.inversionRadius i ^ part α i := by
    simpa only [zero_add,pow_one,Sample.inversionRadius] using logAt_exp α x.u x.z.v 0
  rw [hf,h,Complex.ofReal_mul,Complex.ofReal_prod]
  simp only [atomWeight,Sample.inversionPoint,mul_pow,prod_mul_distrib,Complex.ofReal_pow]
  have he : (∏ i, Complex.exp (Complex.I*(V i.succ:ℂ))^part α i) *
      chord (V 0) = chord (logAt α (V 0) (fun i => V i.succ)) := by
    simp only [chord]
    simp_rw [← Complex.exp_nat_mul,← Complex.exp_sum,← Complex.exp_add]
    congr 1
    simp only [logAt,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
      mul_add,mul_sum]
    rw [add_comm]
    congr 1
    exact sum_congr rfl (fun i _ => by ring)
  rw [← he]
  ring

theorem fullContour_formula (n b : ℕ) (V : Phases r) :
    fullContour x n b V =
      (∏ α : Atom (r+2) b, (1-(exp (logAt α x.u x.z.v):ℂ)*
        chord (logAt α (V 0) (fun i => V i.succ)))⁻¹) *
      inversionWeyl true (x.inversionPoint (fun i => V i.succ)) *
      inversionSingletons true (x.inversionPoint (fun i => V i.succ)) *
      chord (-((n:ℝ)*V 0+∑ i,(x.L i:ℝ)*V i.succ)) := by
  unfold fullContour haarIntegrand
  have hY : angularPoint (fun i => (x.inversionRadius i:ℂ))
      (fun i : Fin (r+2) => (V i.succ:Angle)) = x.inversionPoint (fun i => V i.succ) :=
    funext (angularPoint_coe _ _)
  simp only [angles,hY,angularEuler,eval_atom x b V,eval_numerator,stripExponent_apply]
  rw [LargeBox.negative_phase]
  have hc := LargeBox.negative_character x.L (fun i => V i.succ)
  unfold angles at hc
  rw [hc, chord, Complex.ofReal_neg, mul_neg]
  have he : -(Complex.I*((V 0*n:ℝ):ℂ))+
      -(Complex.I*((∑ i,V i.succ*x.L i:ℝ):ℂ)) =
      -(Complex.I*((n*V 0+∑ i,(x.L i:ℝ)*V i.succ:ℝ):ℂ)) := by
    simp only [mul_comm (V _)]
    push_cast
    ring
  rw [← he,Complex.exp_add]
  ring


def logRadiusAt (n : ℕ) : ℝ := (n:ℝ)*x.u + ∑ i, (x.L i:ℝ)*x.z.v i

private theorem exp_logRadiusAt (n : ℕ) :
    (exp (logRadiusAt x n):ℂ) = (exp x.u:ℂ)^n * ∏ i, (x.inversionRadius i:ℂ)^x.L i := by
  rw [logRadiusAt, exp_add, exp_sum, Complex.ofReal_mul, Complex.ofReal_prod]
  simp only [exp_nat_mul,Complex.ofReal_pow,Sample.inversionRadius]

theorem M_physical (q : Configuration r) (hq : q.Legal) (hu : x.u < 0) {n b : ℕ}
    (hn : q.a ≤ n) (hb : q.a ≤ b)
    (hL : ∀ i, x.L i = q.rows i.succ+weightStaircase (r+2) i) :
    (∫ V in cube (r+3), fullContour x n b V) =
      ((2*π)^(r+3):ℝ) • ((q.M n b:ℂ)*(exp (logRadiusAt x n):ℂ)) := by
  unfold fullContour
  rw [LargeBox.integral_cube _ (continuous_haarIntegrand n _ _ _ _ (admissible x hu)),
    ← firstRow_haar n _ _ _ _ (admissible x hu),exp_logRadiusAt x, ← mul_assoc]
  congr 2
  rw [Parts.M_eq q hq hn hb]
  simp only [Parts.read,Complex.ofReal_intCast]
  congr 1
  rw [numerator,show x.L = _ from funext hL, ← mul_assoc, mul_comm (firstRowPlethysm _ _ _)]

end
end Foulkes.FixedScale.Transition.ActiveLocal
