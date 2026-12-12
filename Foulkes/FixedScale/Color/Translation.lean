import Foulkes.FixedScale.BinaryDifference
import Foulkes.FixedScale.ContinuousGain

namespace Foulkes.FixedScale.Color
open MeasureTheory Set Real
noncomputable section
variable {a b m θ q : ℝ}

def shift (θ a b : ℝ) := thetaLog θ b - thetaLog θ a

theorem shift_nonneg (ha : 0 < a) (hab : a ≤ b) : 0 ≤ shift θ a b := by
  have hs : StrictMono (thetaShape θ) := strictMono_of_deriv_pos fun y => by
    rw [(hasDerivAt_thetaShape θ y).deriv]
    exact exp_pos _
  exact sub_nonneg.mpr (log_le_log (thetaShape_pos ha) (hs.monotone hab))

theorem saddle_eq (ha : 0 < a) (hm : 0 < m) :
    thetaSaddle a θ m = thetaLog θ m - thetaLog θ (a+m) :=
  log_div (thetaShape_pos hm).ne' (thetaShape_pos (add_pos ha hm)).ne'

def diff (θ a b m : ℝ) :=
  binaryLegendre b θ m - binaryLegendre a θ (m+(b-a))

theorem diff_deriv (ha : 0 < a) (hab : a ≤ b) (hm : 0 < m) :
    HasDerivAt (diff θ a b) (shift θ m (m+(b-a))) m := by
  have hb := ha.trans_le hab
  have ht := add_pos_of_pos_of_nonneg hm (sub_nonneg.mpr hab)
  have hd := (hasDerivAt_binaryLegendre (θ:=θ) hb hm).sub
    ((hasDerivAt_binaryLegendre (θ:=θ) ha ht).comp_add_const m (b-a))
  convert hd using 1
  · rfl
  rw [saddle_eq ha ht,saddle_eq hb hm,show a+(m+(b-a))=b+m by ring]
  unfold shift; ring

theorem diff_tangent (ha : 0 < a) (hab : a < b) (hm : 0 < m) :
    diff θ a b m ≤ (m-a)*shift θ a b := by
  have he : diff θ a b a = 0 := by
    unfold diff
    rw [add_sub_cancel, binaryLegendre_eq_logColorAction (ha.trans hab) ha,
      binaryLegendre_eq_logColorAction ha (ha.trans hab)]
    exact sub_eq_zero.mpr (logColorAction_symm (fun _ _ _ _ => intervalIntegrable_thetaLog _ _ _)
      (ha.trans hab).le ha.le)
  have hder := fun t (ht : 0 < t) => diff_deriv (θ:=θ) ha hab.le ht
  have hmono (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
      shift θ y (y+(b-a)) ≤ shift θ x (x+(b-a)) := by
    have h := (binaryShiftLog_strictAnti (θ:=θ) hab)
      (show x-a ∈ Ioi (-a) from by simp; linarith)
      (show y-a ∈ Ioi (-a) from by simp; linarith) (by linarith)
    simp only [binaryShiftLog,show b+(x-a)=x+(b-a) by ring,
      show b+(y-a)=y+(b-a) by ring,add_sub_cancel] at h
    unfold shift; linarith
  have he' : shift θ a (a+(b-a)) = shift θ a b := by rw [add_sub_cancel]
  rcases lt_trichotomy a m with h|rfl|h
  · obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope (diff θ a b)
      (fun y => shift θ y (y+(b-a))) h
      (continuousOn_of_forall_continuousAt fun y hy => (hder y (ha.trans_le hy.1)).continuousAt)
      (fun y hy => hder y (ha.trans hy.1))
    have hu := hmono a t ha ht.1
    rw [he',hd,he,sub_zero,div_le_iff₀ (sub_pos.mpr h),mul_comm] at hu
    exact hu
  · simp [he]
  · obtain ⟨t,ht,hd⟩ := exists_hasDerivAt_eq_slope (diff θ a b)
      (fun y => shift θ y (y+(b-a))) h
      (continuousOn_of_forall_continuousAt fun y hy => (hder y (hm.trans_le hy.1)).continuousAt)
      (fun y hy => hder y (hm.trans hy.1))
    have hu := hmono t a (hm.trans ht.1) ht.2
    rw [he',hd,he,le_div_iff₀ (sub_pos.mpr h)] at hu
    linarith

theorem mass_lower (hb : 0 < b) (hθ : 0 ≤ θ) (hq : q < 0) :
    b * exp (q-θ*b) ≤ binaryPressureMass b q θ := by
  have hq' : q < min 0 (θ*b) := lt_min hq (hq.trans_le (mul_nonneg hθ hb.le))
  have h := intervalIntegral.integral_mono_on hb.le
    (intervalIntegrable_const (c:=exp (q-θ*b))) (binaryDensity_intervalIntegrable hb.le hq')
    fun y hy => by
      have h₁ : exp (q-θ*b) ≤ exp (q-θ*y) :=
        exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left hy.2 hθ) _)
      exact h₁.trans (le_div_self (exp_pos _).le
        (sub_pos.mpr (exp_lt_one_iff.mpr (pressure_argument_neg hq' hy))) (sub_le_self _ (exp_pos _).le))
  simpa [binaryPressureMass] using h

theorem mass_pos (hb : 0 < b) (hθ : 0 ≤ θ) (hq : q < 0) :
    0 < binaryPressureMass b q θ :=
  (mul_pos hb (exp_pos _)).trans_le (mass_lower hb hθ hq)

/-- Translation at a common tilt costs at most the count term in the zero
color, for every count radius below one. -/
theorem zero_color (ha : 0 < a) (hab : a < b) (hθ : 0 ≤ θ) (hq : q < 0) :
    binaryPressure b (q-shift θ a b) θ - binaryPressure a q θ +
      a*shift θ a b + (b-a)*q ≤ 0 := by
  let m := binaryPressureMass b (q-shift θ a b) θ
  have hb := ha.trans hab
  have hu : q-shift θ a b < 0 := sub_neg.mpr (hq.trans_le (shift_nonneg ha hab.le))
  have hm : 0 < m := mass_pos hb hθ hu
  have ht := add_pos hm (sub_pos.mpr hab)
  have h₁ := logColorAction_eq_at_mass hb hm
    (lt_min hu (hu.trans_le (mul_nonneg hθ hb.le))) rfl
  have h₂ := logColorAction_le_pressure ha ht.le (lt_min hq (hq.trans_le (mul_nonneg hθ ha.le)))
  have h := diff_tangent (θ:=θ) ha hab hm
  rw [diff,binaryLegendre_eq_logColorAction hb hm,binaryLegendre_eq_logColorAction ha ht,h₁] at h
  linarith only [h,h₂]
theorem action_difference :
    logColorAction (thetaLog θ) b m - logColorAction (thetaLog θ) a m =
      ∫ y in 0..m, thetaLog θ (b+y) - thetaLog θ (a+y) := by
  have hi (D : ℝ) : IntervalIntegrable (fun y => thetaLog θ (D+y)) volume 0 m := by
    simpa using (intervalIntegrable_thetaLog θ D (D+m)).comp_add_left D (by finiteness)
  unfold logColorAction
  repeat rw [intervalIntegral.integral_sub (f:=fun y => thetaLog θ (_+y))]
  · ring
  all_goals first | exact intervalIntegrable_thetaLog _ _ _ | exact hi _

theorem action_bound {M B : ℝ} (ha : 0 < a) (hab : a ≤ b) (hm : 0 < m)
    (hM : b+m ≤ M) (hB : |θ| *M ≤ B) :
    logColorAction (thetaLog θ) b m - logColorAction (thetaLog θ) a m ≤
      m * shift θ a b - exp (-3*B)/M^2 * (b-a) * m^2 / 2 := by
  let k := exp (-3*B)/M^2 * (b-a)
  have hi (D : ℝ) : IntervalIntegrable (fun y => thetaLog θ (D+y)) volume 0 m := by
    simpa using (intervalIntegrable_thetaLog θ D (D+m)).comp_add_left D (by finiteness)
  have h₁ : IntervalIntegrable (fun y => k*y) volume 0 m :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 m
  have h := intervalIntegral.integral_mono_on hm.le ((hi b).sub (hi a))
    ((intervalIntegrable_const (c:=shift θ a b)).sub h₁) (fun y hy => by
      have hh := binaryShiftLog_drop_bound hab (neg_lt_zero.mpr ha) hy.1
        ((add_le_add_right hy.2 b).trans hM) hB
      simp only [binaryShiftLog,add_zero,sub_zero] at hh
      simp only [shift,k]
      linarith)
  rw [intervalIntegral.integral_sub (f:=fun _ => shift θ a b) (g:=fun y => k*y)
    intervalIntegrable_const h₁,intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    integral_id] at h
  rw [action_difference]
  simpa [k,div_eq_mul_inv,mul_assoc] using h

/-- The gain of every nonzero color is quadratic in its translated mass. -/
theorem positive_color {M B : ℝ} (ha : 0 < a) (hab : a ≤ b) (hθ : 0 ≤ θ) (hq : q < 0)
    (hm : binaryPressureMass b (q-shift θ a b) θ = m)
    (hM : b+m ≤ M) (hB : |θ| * M ≤ B) :
    exp (-3*B)/M^2 * (b-a) * m^2 / 2 ≤
      binaryPressure a q θ - binaryPressure b (q-shift θ a b) θ := by
  have hb := ha.trans_le hab
  have hu : q-shift θ a b < 0 := sub_neg.mpr (hq.trans_le (shift_nonneg ha hab))
  have hp : 0 < m := (mass_pos hb hθ hu).trans_eq hm
  have h₁ := logColorAction_eq_at_mass hb hp
    (lt_min hu (hu.trans_le (mul_nonneg hθ hb.le))) hm
  have h₂ := logColorAction_le_pressure ha hp.le (lt_min hq (hq.trans_le (mul_nonneg hθ ha.le)))
  have h := action_bound ha hab hp hM hB
  linarith only [h,h₁,h₂]

theorem positive_color_weak (ha : 0 < a) (hab : a ≤ b) (hθ : 0 ≤ θ) (hq : q < 0) :
    binaryPressure b (q-shift θ a b) θ ≤ binaryPressure a q θ := by
  have h := positive_color ha hab hθ hq rfl le_rfl le_rfl
  have := sub_nonneg.mpr hab
  apply sub_nonneg.mp
  refine le_trans ?_ h
  positivity

end
end Foulkes.FixedScale.Color
