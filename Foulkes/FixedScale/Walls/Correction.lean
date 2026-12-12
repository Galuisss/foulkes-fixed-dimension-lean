import Foulkes.FixedScale.Walls.Damping
import Foulkes.FixedScale.LargeBox.WeylLimit

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Foulkes.Finite Real Walls
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A δ : ℝ}
    {p : Fin (r+3) → ℂ}

def complexLoad (i : Fin (r+3)) (p : Fin (r+3) → ℂ) : ℂ :=
  ∑ α : Atom r d, (α.val i:ℂ) * (z.deformed p α / (1-z.deformed p α))

def correctionRate (_ : Saddle x n d) := totalShift r / ((n:ℝ)*d)

def complexAdjustment (φ : Phases r) (p : Fin (r+3) → ℂ) :=
  ∑ i, (φ i:ℂ)*(1-z.correctionRate*z.complexLoad i p)

def analyticKernel (v : Phases r) (p : Fin (r+3) → ℂ) :=
  Complex.exp (z.complexCenter (v 0) (spatialPhase v) p +
    Complex.I*z.complexAdjustment (spatialPhase v) p)

def basePoint (z : Saddle x n d) := fun i => (z.v i:ℂ)

theorem deformed_base (α : Atom r d) :
    z.deformed z.basePoint α = (exp (affineColorLog α z.u z.v):ℂ) := by
  simp [basePoint,z.deformed_eq,increment]

theorem complexLoad_base (i) : z.complexLoad i z.basePoint = (weight x i:ℂ) := by
  rw [← z.eqs.2.2 i]
  simp only [complexLoad,deformed_base,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    binaryDensity,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one]

theorem correctionRate_eq (i) :
    1 - z.correctionRate*weight x i = weight x i - extraction x i := by
  have hab : (x.a:ℝ)*x.b = (n:ℝ)*d := by exact_mod_cast z.mult.symm
  have hd := z.d_pos
  have hn := z.n_pos
  have ht := offset_sum (r:=r)
  rw [correctionRate,totalShift,weight,rescale,hab,extraction,Nat.cast_add]
  rw [show offset r i = _ from rfl]
  field_simp
  unfold offset
  ring

theorem complexAdjustment_base (φ : Phases r) :
    z.complexAdjustment φ z.basePoint = (adjustment x φ:ℂ) := by
  simp only [complexAdjustment,complexLoad_base,adjustment,Complex.ofReal_sum,Complex.ofReal_mul,
    ← z.correctionRate_eq,Complex.ofReal_sub,Complex.ofReal_one]

theorem analyticKernel_base (v : Phases r) :
    z.analyticKernel v z.basePoint * z.weyl (spatialPhase v) = z.centered v := by
  simp only [analyticKernel,complexCenter,deformed_base,complexAdjustment_base,Complex.exp_add,
    centered,centeredLog]
  ring

def loadConstant (r : ℕ) (A : ℝ) := exp 1 / (1-maxRadius A) * momentBound r

theorem loadConstant_pos (hA : 1 ≤ A) : 0 < loadConstant r A := by
  have := sub_pos.mpr (maxRadius_lt hA)
  unfold loadConstant momentBound; positivity

theorem complexLoad_bound (h : z.Regular A) (hδ : Small r A δ)
    (hp : p ∈ disk z.v z.inverseLength δ) (i : Fin (r+3)) :
    ‖z.complexLoad i p‖ ≤ loadConstant r A * ((n:ℝ)*d) := by
  have hA := zero_lt_one.trans_le h.one
  have hq := sub_pos.mpr (maxRadius_lt h.one)
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (z.tilt_sum h)
    (by positivity : 0 ≤ (d:ℝ)*(exp 1/(1-maxRadius A)))).trans_eq ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro α _
    have ht : ‖z.deformed p α‖ ≤ exp 1*z.tilted A α := by
      rw [z.deformed_eq,Complex.norm_exp,Complex.add_re,Complex.ofReal_re]
      exact (exp_le_exp.mpr (add_le_add le_rfl (Complex.re_le_norm _))).trans
        ((le_mul_of_one_le_right (exp_pos _).le
          (one_le_exp_iff.mpr (div_nonneg (z.distance_nonneg α) (by positivity : 0 ≤ 32*A)))).trans
            (z.deformed_upper h.one hδ hp α))
    have ha : (α.val i:ℝ) ≤ d := by
      exact_mod_cast ((single_le_sum (f:=α.val) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq
        (mem_piAntidiag.mp α.property).1)
    have he : 1-maxRadius A ≤ ‖1-z.deformed p α‖ := by
      simpa using (sub_le_sub_left (z.deformed_norm h hδ hp α) ‖(1:ℂ)‖).trans
        (norm_sub_norm_le 1 _)
    rw [norm_mul,Complex.norm_natCast,norm_div,mul_assoc,div_mul_eq_mul_div]
    exact mul_le_mul ha (div_le_div₀ ((norm_nonneg _).trans ht) ht hq he)
      (by positivity) (by positivity)
  · unfold loadConstant; ring

def adjustmentConstant (r : ℕ) (A : ℝ) :=
  (r+3:ℝ) * (π * (1+totalShift r*loadConstant r A))

theorem complexAdjustment_bound (h : z.Regular A) (hδ : Small r A δ)
    (hp : p ∈ disk z.v z.inverseLength δ) (φ : Phases r) (hφ : ∀ i, |φ i| ≤ π) :
    ‖z.complexAdjustment φ p‖ ≤ adjustmentConstant r A := by
  have ht : 0 < totalShift r := offset_sum
  have hn := z.n_pos
  have hd := z.d_pos
  refine (norm_sum_le _ _).trans ?_
  suffices ∀ i, ‖(φ i:ℂ)*(1-z.correctionRate*z.complexLoad i p)‖ ≤
      π * (1+totalShift r*loadConstant r A) by
    simpa [adjustmentConstant] using sum_le_sum (s:=univ) (fun i _ => this i)
  intro i
  rw [norm_mul,Complex.norm_real,norm_eq_abs]
  refine mul_le_mul (hφ i) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) pi_pos.le
  rw [norm_one,norm_mul,Complex.norm_real,norm_eq_abs,correctionRate,abs_of_pos (by positivity)]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (z.complexLoad_bound h hδ hp i)
    (by positivity)).trans_eq ?_)
  field_simp

end
end Foulkes.FixedScale.LargeBox.Saddle
