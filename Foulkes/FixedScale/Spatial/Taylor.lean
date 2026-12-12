import Foulkes.FixedScale.Spatial.CompactForm

namespace Foulkes.FixedScale.Spatial.Saddle
open Finset Real Filter Topology Transition
open LargeBox (Phases)
noncomputable section
variable {r d : ℕ} {w : Fin (r+2) → ℝ} {u M : ℝ} (z : Saddle d w u) (joint : Bool)

def thirdFactor (r : ℕ) (M : ℝ) := 32*momentCost (r+2)^2*lowerConstant r M

theorem scaled_third (hw : 2^(r+3) < w 0) (hm : -M ≤ u) (v : Phases r) (i : Fin (r+2)) :
    z.box.cumulant (parts (r+2) d 2) u (pad z.v) (Pi.single i 3) Box.binaryThird *
       |(z.box.width i:ℝ)*angle (z.scale joint v) i|^3 ≤
      thirdFactor r M*|v i.succ|^3/√(z.mass i) := by
  let x := angle (z.scale joint v) i
  have ht := coordinate_third (nonsingleton (r+2) d) z.count z.neg i
  have he : z.box.cumulant (parts (r+2) d 2) u (pad z.v) (Pi.single i 3) Box.binaryThird *
      |(z.box.width i:ℝ)*x|^3 =
      (∑ α ∈ parts (r+2) d 2, Box.binaryThird (logAt α u z.v)*coordinate z.v α i^3) *
        |width z.v i*x|^3 := by
    rw [Box.Rectangle.cumulant,sum_mul,sum_mul]
    apply sum_congr rfl
    intro α _
    rw [Box.prod_single_exponent (fun j n => z.box.scaledOccupation α j ^ n)
        (fun _ => pow_zero _),pad_logAt,mul_assoc,mul_assoc,← mul_pow,← mul_pow]
    have h₁ : (0:ℝ) < z.box.width i := Nat.cast_pos.mpr (z.box.width_pos i)
    have h₂ := z.width_pos i
    rw [abs_mul,abs_mul,abs_of_pos h₁,abs_of_pos h₂,← mul_assoc,Box.Rectangle.scaledOccupation,
      div_mul_cancel₀ _ h₁.ne',← mul_assoc (coordinate _ _ _),coordinate,mul_assoc _ (slack _ _),
      show slack z.v i * width z.v i = 1 from mul_inv_cancel₀ (slack_pos z.neg _).ne',mul_one]
    rfl
  rw [he]
  have hq := z.mass_pos i
  have hv : width z.v i*x = v i.succ/√(z.mass i) := z.angle_eval _ _ _
  rw [hv,abs_div,abs_of_pos (sqrt_pos.mpr hq),div_pow,
    show (√(z.mass i))^3 = z.mass i*√(z.mass i) by rw [pow_succ,sq_sqrt hq.le]]
  have ht' : 32*(momentCost (r+2)^2*amount z.v i) ≤ thirdFactor r M*z.mass i := by
    unfold thirdFactor
    linarith only [mul_le_mul_of_nonneg_left (z.amount_le hw hm i) (sq_nonneg (momentCost (r+2)))]
  exact (mul_le_mul_of_nonneg_right (ht.trans ht') (by positivity)).trans_eq (by field_simp)

theorem variance_eq :
    Box.countVariance (parts (r+2) d 2) u (pad z.v) = z.variance := by
  simp only [Box.countVariance,variance,pad_logAt]

def countError (joint : Bool) (v : Phases r) :=
  if joint then 2*|v 0|^3/(Box.countPole u*√z.variance) else 0

theorem scaled_count_third (hu : joint = true → u < 0) (v : Phases r) :
    z.box.cumulant (parts (r+2) d 2) u (pad z.v) 0 Box.binaryThird *
      |countPhase joint (z.scale joint v)|^3 ≤ z.countError joint v := by
  cases joint
  · simp [countPhase,countError]
  have hv := z.variance_pos
  have hu' := hu rfl
  have hl : ∀ i,pad z.v i ≤ 0 := by
    intro i;cases i using Fin.cases with
    | zero => exact le_rfl
    | succ i => exact (z.neg i).le
  have ht := z.box.count_cumulant_third (S:=parts (r+2) d 2) (Box.countPole_pos hu')
    (fun α _ => Box.atom_gap_ge_countPole hl α)
  rw [z.variance_eq] at ht
  refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_
  simp only [countPhase,ite_true,scale_eval,sizes,Fin.cons_zero,countSize,countError]
  rw [abs_div,abs_of_pos (sqrt_pos.mpr hv),div_pow,show (√z.variance)^3 =
    z.variance*√z.variance by rw [pow_succ,sq_sqrt hv.le]]
  have := Box.countPole_pos hu'
  field_simp

def localLog (v : Phases r) :=
  Box.centeredLog (parts (r+2) d 2) u (pad z.v) (countPhase joint (z.scale joint v))
    (pad (angle (z.scale joint v)))

theorem local_taylor (hu : joint = true → u < 0) (hw : 2^(r+3) < w 0) (hm : -M ≤ u)
    (v : Phases r) :
    ‖z.localLog joint v + (z.halfForm joint v:ℂ)‖ ≤
      2*(r+3:ℝ)^3 * (z.countError joint v +
        ∑ i, thirdFactor r M*|v i.succ|^3/√(z.mass i)) := by
  rw [localLog,halfForm,quadratic,Complex.ofReal_div,Complex.ofReal_ofNat]
  refine (z.box.gaussian_cubic_control z.atom_lt rfl).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (z.scaled_count_third joint hu v)
    (sum_le_sum fun i _ => z.scaled_third joint hw hm v i)) (by positivity)

end
end Foulkes.FixedScale.Spatial.Saddle
