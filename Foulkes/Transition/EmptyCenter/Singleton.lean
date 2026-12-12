import Foulkes.Transition.EmptyCenter.Split

namespace Foulkes.FixedScale.Transition.EmptyCenter

open Finset Real Spatial Spatial.Saddle Walls
open LargeBox (Phases)
open scoped Classical
noncomputable section

variable {r : ℕ}

theorem singleton_curvature_le {v : ℝ} (hv : v < 0) :
    binaryCurvature (v+ (1-exp v)/2) ≤ 4*exp 1*exp v/(1-exp v)^2 := by
  let a := v+(1-exp v)/2
  have ha : a ≤ v/2 := by
    unfold a
    linarith only [add_one_le_exp v]
  have ha' : a < 0 := ha.trans_lt (by linarith)
  have hnum : exp a ≤ exp 1*exp v := by
    rw [← exp_add]
    apply exp_le_exp.mpr
    unfold a
    linarith only [exp_pos v]
  have hsq : exp (v/2)^2 = exp v := by rw [← exp_nat_mul]; congr 1; norm_num; ring
  have hQ : 0 < 1-exp v := sub_pos.mpr (exp_lt_one_iff.mpr hv)
  have hh : 1-exp v ≤ 2*(1-exp a) := by
    rw [← hsq]
    have he := exp_le_exp.mpr ha
    nlinarith only [sq_nonneg (1-exp (v/2)),he]
  unfold binaryCurvature
  change exp a/(1-exp a)^2 ≤ _
  rw [div_le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr (exp_lt_one_iff.mpr ha'))) (sq_pos_of_pos hQ)]
  have h := pow_le_pow_left₀ hQ.le hh 2
  have h' := mul_le_mul hnum h (sq_nonneg _) (by positivity)
  nlinarith only [h']

def singletonVarianceConstant (r : ℕ) :=
  (r+2:ℝ)*(4*exp 1*lowerConstant r 0)

theorem singletonCenter_bound (x : Sample r) (hu : x.u = 0) (hw : 2^(r+3) < x.w 0)
    {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/8) {ξ : ℂ}
    (hξ : ∀ i : Fin (r+1), ‖ξ‖ ≤ e*slack x.z.v i.succ)
    {p : Fin (r+2) → ℂ} (hp : p ∈ disk x.z.v (slack x.z.v) e) (V : Phases r) :
    ‖∑ i : Fin (r+2), letterCenter ξ p (x.phi false V) (Pi.single i 1)‖ ≤
      singletonVarianceConstant r/volume x.z.v*‖V‖^2 := by
  let φ := x.phi false V
  let R := volume x.z.v
  have hR : 0 < R := zero_lt_one.trans_le (volume_ge x.z.neg)
  have hB (i : Fin (r+2)) : ‖letterCenter ξ p φ (Pi.single i 1)‖ ≤
      (4*exp 1*lowerConstant r 0/R)*‖V‖^2 := by
    have ht : (tilt ξ (Pi.single i 1)+p i).re ≤ inflate x.z.v i := by
      have h₁ := (Complex.re_le_norm (p i-(x.z.v i:ℂ))).trans (hp i)
      have h₂ : ‖tilt ξ (Pi.single i 1)‖ ≤ e*slack x.z.v i := by
        unfold tilt
        split_ifs with h
        · cases i using Fin.cases with
          | zero =>
            obtain ⟨j,hj⟩ := h
            exact False.elim ((by
              simpa only [Pi.single_eq_of_ne (Fin.succ_ne_zero j)] using hj : (0:ℕ)<0).false)
          | succ i => exact hξ i
        rw [norm_zero]
        exact mul_nonneg he (slack_pos x.z.neg i).le
      have h₃ := (Complex.re_le_norm _).trans h₂
      simp only [Complex.sub_re,Complex.ofReal_re] at h₁
      unfold inflate
      rw [Complex.add_re]
      linarith only [h₁,h₃,mul_le_mul_of_nonneg_right he' (slack_pos x.z.neg i).le,
        slack_pos x.z.neg i]
    have hi := singleton_curvature_le (x.z.neg i)
    change binaryCurvature (inflate x.z.v i) ≤
      4*exp 1*exp (x.z.v i)/(slack x.z.v i)^2 at hi
    rw [letterCenter_single,phase]
    refine (norm_centered_realPhase_le (inflate_neg x.z.neg i) ht _).trans
      ((mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans ?_)
    have ha := x.z.amount_le (M:=0) hw (by simp [hu]) i
    have hy : exp (x.z.v i) ≤ lowerConstant r 0*x.z.mass i/R :=
      (le_div_iff₀ hR).mpr ha
    have hscale : x.z.mass i * (width x.z.v i*φ i)^2 = (V i.succ)^2 := by
      have h := congrArg (fun a : ℝ => a^2) (x.z.angle_eval false V i)
      change (width x.z.v i*φ i)^2 = _ at h
      rw [h,div_pow,sq_sqrt (x.z.mass_pos i).le,mul_div_cancel₀ _ (x.z.mass_pos i).ne']
    have hv : (V i.succ)^2 ≤ ‖V‖^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm V _) _
    calc
      _ = 4*exp 1*exp (x.z.v i)*(width x.z.v i*φ i)^2 := by
        change _ = 4*exp 1*exp (x.z.v i)*((slack x.z.v i)⁻¹*φ i)^2
        rw [mul_pow,inv_pow,div_eq_mul_inv]
        ring
      _ ≤ 4*exp 1*(lowerConstant r 0*x.z.mass i/R)*(width x.z.v i*φ i)^2 := by gcongr
      _ = (4*exp 1*lowerConstant r 0/R)*(V i.succ)^2 := by rw [← hscale]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv (by have := lowerConstant_pos r 0; positivity)
  refine ((norm_sum_le _ _).trans (sum_le_sum (fun i _ => hB i))).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
  unfold singletonVarianceConstant
  ring

end
end Foulkes.FixedScale.Transition.EmptyCenter
