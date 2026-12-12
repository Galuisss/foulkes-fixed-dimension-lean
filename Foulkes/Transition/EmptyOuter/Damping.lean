import Foulkes.Transition.EmptyOuter.ColorBox
import Foulkes.Transition.Box.SaddleEnvelope

namespace Foulkes.FixedScale.Transition.EmptyOuter

open Finset Real Spatial Spatial.Sample
open LargeBox (Phases)
noncomputable section

variable {r : ℕ}

private theorem mass_le_odds (x : Sample r) (i : Fin (r+2)) :
    x.z.mass i ≤ (2*exp (1/2))* (volume x.z.v*odds x i) := by
  have h := x.z.mass_le i
  have hw := mul_le_mul_of_nonneg_right (x.z.radius_le i)
    (show 0 ≤ volume x.z.v from (zero_le_one.trans (volume_ge x.z.neg)))
  have he := mul_le_mul_of_nonneg_left (odds_compare x i) (exp_pos (1/2)).le
  rw [← mul_assoc,← exp_add,show (1/2:ℝ)+ -1/2 = 0 by ring,exp_zero,one_mul] at he
  refine h.trans ?_
  unfold amount
  calc
    _ ≤ 2*(volume x.z.v*x.z.sparsity i) := by
      rw [mul_comm (volume x.z.v) (x.z.sparsity i)]
      exact mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)
    _ = (2*volume x.z.v)*x.z.sparsity i := by ring
    _ ≤ (2*volume x.z.v)*(exp (1/2)*odds x i) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num) (zero_le_one.trans (volume_ge x.z.neg)))
    _ = _ := by ring

private theorem width_le_mass (x : Sample r) {M : ℝ} (hw : 2^(r+3) < x.w 0)
    (hm : -M ≤ x.u) (i : Fin (r+2)) :
    width x.z.v i ≤ (1+Saddle.lowerConstant r M)*(1+x.z.mass i) := by
  have hW : width x.z.v i ≤ volume x.z.v := by
    unfold volume
    rw [← mul_prod_erase _ _ (mem_univ i)]
    exact le_mul_of_one_le_right (x.z.width_pos i).le (one_le_prod₀ fun j _ => width_ge x.z.neg j)
  have h := (mul_le_mul_of_nonneg_left hW (exp_pos _).le).trans (x.z.amount_le hw hm i)
  change exp (x.z.v i)*width x.z.v i ≤ _ at h
  rw [width_div x.z.neg i] at h
  nlinarith only [h,(x.z.mass_pos i).le,(Saddle.lowerConstant_pos r M).le]

def penalty (x : Sample r) (V : Phases r) : ℝ :=
  (V 0)^2 + spatialPenalty x (x.phi false V)

theorem penalty_nonneg (x : Sample r) (V : Phases r) : 0 ≤ penalty x V :=
  add_nonneg (sq_nonneg _) (spatialPenalty_nonneg _ _)

private def polyConstant (r : ℕ) (M : ℝ) : ℝ :=
  1+4*(2*exp (1/2))+π^2*(1+Saddle.lowerConstant r M)^2*(1+2*exp (1/2))^3

private theorem polyConstant_pos (r : ℕ) (M : ℝ) : 0 < polyConstant r M := by
  unfold polyConstant
  positivity

private theorem norm_sq_le_penalty (x : Sample r) {M : ℝ} (hw : 2^(r+3) < x.w 0)
    (hm : -M ≤ x.u) {V : Phases r} (hV : V ∈ x.inversionDomain false) :
    1+‖V‖^2 ≤ polyConstant r M*(1+penalty x V)^3 := by
  let P := penalty x V
  let A : ℝ := 2*exp (1/2)
  let L := 1+Saddle.lowerConstant r M
  have hL : 0 ≤ L := add_nonneg zero_le_one (Saddle.lowerConstant_pos r M).le
  have hP : 0 ≤ P := penalty_nonneg x V
  have hPc : (V 0)^2 ≤ P := le_add_of_nonneg_right (spatialPenalty_nonneg _ _)
  have h₁ : 1 ≤ (1+P)^3 := one_le_pow₀ (by linarith only [hP])
  have h₃ : 1+P ≤ (1+P)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ 1+P by linarith only [hP])
      (show (1:ℕ) ≤ 3 by decide)
  have hi (i : Fin (r+2)) : (V i.succ)^2 ≤
      (4*A+π^2*L^2*(1+A)^3)*(1+P)^3 := by
    let φ := x.phi false V i
    let m := x.z.mass i
    let W := width x.z.v i
    let b := (steps x.z.v i:ℝ)*|φ|
    have hW := x.z.width_pos i
    have hm₀ := x.z.mass_pos i
    have hm₁ := mass_le_odds x i
    have hφ : |φ| ≤ π := abs_le.mpr ⟨(hV.2 i (Set.mem_univ _)).1.le,(hV.2 i (Set.mem_univ _)).2⟩
    have hV' : |V i.succ| = W * |φ| * √m := by
      have he := congrArg abs (x.z.angle_eval false V i)
      rw [abs_mul,abs_of_pos hW,abs_div,abs_of_pos (sqrt_pos.mpr hm₀)] at he
      exact ((eq_div_iff (sqrt_pos.mpr hm₀).ne').mp he).symm
    have hcoord : volume x.z.v*(odds x i*(min 1 b)^2) ≤ P := by
      have hh := single_le_sum (s:=univ)
        (f:=fun j => odds x j*(min 1 ((steps x.z.v j:ℝ)*|x.phi false V j|))^2)
        (fun j _ => mul_nonneg (odds_nonneg x j) (sq_nonneg _)) (mem_univ i)
      exact (mul_le_mul_of_nonneg_left hh (zero_le_one.trans (volume_ge x.z.neg))).trans
        (le_add_of_nonneg_left (sq_nonneg _))
    by_cases hb : b ≤ 1
    · rw [min_eq_right hb] at hcoord
      have hh : |V i.succ| ≤ 2*b*√m := by
        rw [hV']
        exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_steps x.z.neg i)
          (abs_nonneg φ)).trans_eq (by unfold b; ring)) (sqrt_nonneg _)
      have hv := pow_le_pow_left₀ (abs_nonneg _) hh 2
      rw [sq_abs,mul_pow,mul_pow,sq_sqrt hm₀.le] at hv
      have hq : (V i.succ)^2 ≤ 4*A*P := calc
        _ ≤ (2:ℝ)^2*b^2*m := hv
        _ ≤ (2:ℝ)^2*b^2*(A*(volume x.z.v*odds x i)) :=
          mul_le_mul_of_nonneg_left hm₁ (by positivity)
        _ = 4*A*(volume x.z.v*(odds x i*b^2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hcoord (by unfold A; positivity)
      exact hq.trans ((mul_le_mul_of_nonneg_left (show P ≤ (1+P)^3 by linarith only [h₃])
        (by unfold A; positivity)).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (by positivity)))
    · rw [min_eq_left (le_of_not_ge hb),one_pow,mul_one] at hcoord
      have hmq : m ≤ A*P := hm₁.trans (mul_le_mul_of_nonneg_left hcoord (by positivity))
      have hW' : W ≤ L*(1+m) := width_le_mass x hw hm i
      have hv : (V i.succ)^2 ≤ π^2*W^2*m := by
        have hh := pow_le_pow_left₀ (abs_nonneg _)
          (hV'.trans_le (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hφ hW.le) (sqrt_nonneg _))) 2
        rw [sq_abs,mul_pow,mul_pow,sq_sqrt hm₀.le] at hh
        exact hh.trans_eq (by ring)
      have hh : 1+m ≤ (1+A)*(1+P) := by
        nlinarith only [hmq,hP,show 0 ≤ A by unfold A; positivity]
      have hF : W ≤ L*((1+A)*(1+P)) :=
        hW'.trans (mul_le_mul_of_nonneg_left hh hL)
      calc
        _ ≤ π^2*W^2*m := hv
        _ ≤ π^2*(L*((1+A)*(1+P)))^2*((1+A)*(1+P)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW.le hF 2)
            (sq_nonneg _)) ((le_add_of_nonneg_left zero_le_one : m ≤ 1+m).trans hh)
            hm₀.le (by positivity)
        _ = π^2*L^2*(1+A)^3*(1+P)^3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by unfold A; positivity)) (by positivity)
  have hR : 0 ≤ (4*A+π^2*L^2*(1+A)^3)*(1+P)^3 := by unfold A; positivity
  have hcoord : ∀ i : Fin (r+3), (V i)^2 ≤
      (4*A+π^2*L^2*(1+A)^3)*(1+P)^3 := by
    intro i
    cases i using Fin.cases with
    | zero =>
      refine hPc.trans ((show P ≤ (1+P)^3 by linarith only [h₃]).trans ?_)
      have he : 1 ≤ 4*A+π^2*L^2*(1+A)^3 := by
        have hE := one_le_exp_iff.mpr (by norm_num : (0:ℝ) ≤ 1/2)
        unfold A
        linarith only [hE,show 0 ≤ π^2*L^2*(1+2*exp (1/2))^3 by positivity]
      exact le_mul_of_one_le_left (by positivity) he
    | succ i => exact hi i
  have hNorm := (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 (fun i => by
    rw [Real.norm_eq_abs]
    exact (le_sqrt (abs_nonneg _) hR).2 (by rw [sq_abs]; exact hcoord i))
  have hSq := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
  rw [sq_sqrt hR] at hSq
  unfold polyConstant
  change 1+‖V‖^2 ≤ (1+4*A+π^2*L^2*(1+A)^3)*(1+P)^3
  nlinarith only [hSq,h₁]

def paddedColorConstant (r : ℕ) (M c : ℝ) (N : ℕ) : ℝ :=
  let k := min c 1
  exp k * ((3*N).factorial:ℝ)* (polyConstant r M)^N/k^(3*N)

theorem paddedColorConstant_pos (r : ℕ) (M : ℝ) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    0 < paddedColorConstant r M c N := by
  unfold paddedColorConstant
  have := polyConstant_pos r M
  have := lt_min hc zero_lt_one
  positivity

theorem padded_color_decay (x : Sample r) {M : ℝ} (hw : 2^(r+3) < x.w 0)
    (hm : -M ≤ x.u) {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∀ V ∈ x.inversionDomain false,
      exp (-(c*spatialPenalty x (x.phi false V))) * exp (-(V 0)^2) ≤
      paddedColorConstant r M c N/(1+‖V‖^2)^N := by
  let k := min c 1
  have hk : 0 < k := lt_min hc zero_lt_one
  let D := polyConstant r M
  have hD := polyConstant_pos r M
  intro V hV
  change _ ≤ (exp k * ((3*N).factorial:ℝ)*D^N/k^(3*N))/(1+‖V‖^2)^N
  let P := penalty x V
  have hP := penalty_nonneg x V
  have hE : exp (-(c*spatialPenalty x (x.phi false V))) * exp (-(V 0)^2) ≤ exp (-(k*P)) := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_right (min_le_left c 1) (spatialPenalty_nonneg x (x.phi false V))
    have h₂ := mul_le_mul_of_nonneg_right (min_le_right c 1) (sq_nonneg (V 0))
    unfold P penalty
    linarith only [h₁,h₂]
  refine hE.trans ?_
  have hF : 0 < ((3*N).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hb := (div_le_iff₀ hF).mp
    (pow_div_factorial_le_exp (k*(1+P)) (by positivity) (3*N))
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1+‖V‖^2)
    (norm_sq_le_penalty x hw hm hV) N
  rw [mul_pow,← pow_mul] at hh
  rw [le_div_iff₀ (by positivity)]
  apply (le_div_iff₀ (pow_pos hk _)).2
  calc
    _ ≤ (exp (-(k*P))*D^N)*(k*(1+P))^(3*N) := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (exp_pos _).le)
        (pow_nonneg hk.le _)).trans_eq (by ring)
    _ ≤ (exp (-(k*P))*D^N)*(exp (k*(1+P))*((3*N).factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      have he : exp (-(k*P))*exp (k*(1+P)) = exp k := by rw [← exp_add]; congr 1; ring
      linear_combination ((3*N).factorial:ℝ)*D^N*he

end
end Foulkes.FixedScale.Transition.EmptyOuter
