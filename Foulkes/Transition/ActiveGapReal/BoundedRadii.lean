import Foulkes.Transition.ActiveGapReal.BoundedTilt
import Foulkes.Transition.ActiveGapReal.Shell

namespace Foulkes.FixedScale.Transition.ActiveGapReal

open Finset Real Spatial
noncomputable section

variable {r d : ℕ} {q : Configuration r} {u M C : ℝ}

private theorem support_radius (z : Saddle d (ActiveReal.loads q) u)
    (hw : 2^(r+3) < ActiveReal.loads q 0) (hm : -M ≤ u) (hC : 0 < C)
    (hV : q.scale ≤ C*volume z.v) (i : Fin (r+2)) :
    (Saddle.sensitivity r M/(Saddle.lowerConstant r M*C))*q.scale*exp (z.v i) ≤
      z.support M i := by
  let D := Saddle.lowerConstant r M
  let P := Saddle.sensitivity r M/(D*C)
  have hD : 0 < D := Saddle.lowerConstant_pos _ _
  have hP : 0 < P := div_pos (Saddle.sensitivity_pos _ _) (mul_pos hD hC)
  have hi : 0 < (steps z.v i:ℝ) := Nat.cast_pos.mpr (steps_pos z.neg i)
  apply le_of_mul_le_mul_right _ hi
  have hwid : 0 ≤ width z.v i-1 := sub_nonneg.mpr (width_ge z.neg i)
  change P*q.scale*exp (z.v i)*(steps z.v i:ℝ) ≤ _
  calc
    _ ≤ P*q.scale*exp (z.v i)*width z.v i :=
      mul_le_mul_of_nonneg_left (steps_le z.neg i) (by have := q.scale_pos; positivity)
    _ = P*q.scale*(width z.v i-1) := by rw [mul_assoc, width_div z.neg i]
    _ ≤ P*(C*volume z.v)*(width z.v i-1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV hP.le) hwid
    _ = (Saddle.sensitivity r M/D)*((width z.v i-1)*volume z.v) := by
      unfold P
      field_simp
    _ ≤ (Saddle.sensitivity r M/D)*(D*ActiveReal.loads q i) :=
      mul_le_mul_of_nonneg_left (z.lower hw hm i) (div_nonneg (Saddle.sensitivity_pos _ _).le hD.le)
    _ = Saddle.sensitivity r M*ActiveReal.loads q i := by rw [div_mul_eq_mul_div]; field_simp
    _ ≤ _ := z.support_lower M i

/-- Quantitative head-radius comparison with the untilted reference.
The energy in the right hand side evaluates both points at the same
count tilt and the same degree cap. -/
theorem head_reference_distance (ref : ActiveReal.Reference q) (z : Saddle d (ActiveReal.loads q) u)
    (hw : 2^(r+3) < ActiveReal.loads q 0) (hM : 0 ≤ M) (hm : -M ≤ u)
    (hC : 0 < C) (hV : q.scale ≤ C*volume z.v)
    (hA : q.aScale ≤ C*(width z.v 0-1)) (hAhi : width z.v 0 ≤ C*q.aScale)
    (href : q.aScale ≤ C*(width ref.v 0-1)) :
    let E := energy (parts (r+2) d 2) u z.v u ref.v/q.scale
    let P := Saddle.sensitivity r M/(Saddle.lowerConstant r M*C)*exp (-1)
    let K := C^2*(1+2*(2^(r+2)*Saddle.lowerConstant r M)*(Saddle.volumeConstant r M*(r+3)))
    q.aScale*|z.v 0-ref.v 0| ≤ (2*C)*√(2*(4+2*K)/P*E) := by
  dsimp only
  let E := energy (parts (r+2) d 2) u z.v u ref.v/q.scale
  let P := Saddle.sensitivity r M/(Saddle.lowerConstant r M*C)*exp (-1)
  let K := C^2*(1+2*(2^(r+2)*Saddle.lowerConstant r M)*(Saddle.volumeConstant r M*(r+3)))
  let w := (steps z.v 0:ℝ)*|z.v 0-ref.v 0|
  have hQ := q.scale_pos
  have hE₀ : 0 ≤ energy (parts (r+2) d 2) u z.v u ref.v :=
    energy_nonneg (nonsingleton _ _) z.count z.neg z.count ref.neg
  have hE : 0 ≤ E := div_nonneg hE₀ hQ.le
  have hP : 0 < P := by
    unfold P
    exact mul_pos (div_pos (Saddle.sensitivity_pos _ _) (mul_pos (Saddle.lowerConstant_pos _ _) hC))
      (exp_pos _)
  have hw₀ : 0 ≤ w := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hwK : w ≤ K := by
    have hh := mul_le_mul_of_nonneg_left href hC.le
    have hstep : (steps z.v 0:ℝ) ≤ C^2*(width ref.v 0-1) :=
      (steps_le z.neg 0).trans (hAhi.trans (hh.trans_eq (by ring)))
    refine (mul_le_mul_of_nonneg_right hstep (abs_nonneg _)).trans ?_
    calc
      _ = C^2*(|z.v 0-ref.v 0| * (width ref.v 0-1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (ActiveReal.reference_width_distance ref z hw hM hm 0) (sq_nonneg C)
  have hK : 0 ≤ K := hw₀.trans hwK
  have hσ : P*q.scale ≤ z.support M 0 := by
    refine (show P*q.scale ≤ _ from ?_).trans (support_radius z hw hm hC hV 0)
    have h := exp_le_exp.mpr (z.large_head hw)
    exact (mul_le_mul_of_nonneg_left h (show
      0 ≤ Saddle.sensitivity r M/(Saddle.lowerConstant r M*C)*q.scale by
      exact mul_nonneg (div_nonneg (Saddle.sensitivity_pos _ _).le
        (mul_pos (Saddle.lowerConstant_pos _ _) hC).le) hQ.le)).trans_eq'
      (by unfold P; ring)
  have hh := z.compare_energy_at z.count ref.neg hw hm 0
  change z.support M 0*w^2 ≤ _ at hh
  have hb := (mul_le_mul_of_nonneg_right hσ (sq_nonneg w)).trans
    (hh.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hwK (by norm_num : (0:ℝ) ≤ 2)))
      (mul_nonneg (by norm_num) hE₀)))
  have hw' : w ≤ √(2*(4+2*K)/P*E) := by
    apply (le_sqrt hw₀ (by positivity)).2
    have hb' : w^2*(P*q.scale) ≤
        2*energy (parts (r+2) d 2) u z.v u ref.v*(4+2*K) :=
      hb.trans_eq' (by ring)
    have ht := (le_div_iff₀ (mul_pos hP hQ)).mpr hb'
    exact ht.trans_eq (by unfold E; simp only [div_eq_mul_inv,mul_inv]; ring)
  change _ ≤ (2*C)*√(2*(4+2*K)/P*E)
  have hstep : q.aScale ≤ (2*C)*(steps z.v 0:ℝ) := hA.trans
    ((mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans (le_steps z.neg 0)) hC.le).trans_eq
      (by ring))
  exact ((mul_le_mul_of_nonneg_right hstep (abs_nonneg _)).trans_eq
    (by unfold w; ring)).trans (mul_le_mul_of_nonneg_left hw' (by positivity))

private theorem square_truncated {σ E b x : ℝ} (hσ : 0 ≤ σ) (hE : 0 ≤ E)
    (hx : 0 ≤ x) (hxb : x ≤ b) (h : σ*b^2 ≤ 2*E*(4+2*b)) :
    σ*(min 1 x)^2 ≤ 12*E := by
  have hmin : 0 ≤ min 1 x := le_min zero_le_one hx
  rcases le_total b 1 with hb|hb
  · have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hmin ((min_le_right _ _).trans hxb) 2) hσ
    exact (hh.trans h).trans (by nlinarith only [mul_le_mul_of_nonneg_left hb hE])
  · have hh : σ*b^2 ≤ 12*E*b := h.trans (by nlinarith only [mul_le_mul_of_nonneg_left hb hE])
    have hh' : σ*b ≤ 12*E := by
      apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hb)
      simpa only [pow_two,mul_assoc] using hh
    have h₁ : σ ≤ σ*b := le_mul_of_one_le_right hσ hb
    exact (mul_le_of_le_one_right hσ (pow_le_one₀ hmin (min_le_left _ _))).trans (h₁.trans hh')

theorem exp_distance_min {a b : ℝ} :
    |exp a-exp b| ≤ max (exp a) (exp b)*min 1 |a-b| := by
  wlog hab : b ≤ a generalizing a b
  · simpa only [abs_sub_comm,max_comm] using this (a:=b) (b:=a) (le_of_not_ge hab)
  rw [max_eq_left (exp_le_exp.mpr hab),abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr hab)),
    abs_of_nonneg (sub_nonneg.mpr hab)]
  have h : 1-exp (b-a) ≤ min 1 (a-b) :=
    le_min (sub_le_self _ (exp_pos _).le) (by linarith only [add_one_le_exp (b-a)])
  refine (mul_le_mul_of_nonneg_left h (exp_pos a).le).trans_eq' ?_
  rw [mul_sub,mul_one,← exp_add,show a+(b-a)=b by ring]

/-- Even sparse colors have close actual radii. The comparison is in
absolute radius, so a small color need not have a stable logarithm. -/
theorem color_reference_distance (ref : ActiveReal.Reference q) (z : Saddle d (ActiveReal.loads q) u)
    (hw : 2^(r+3) < ActiveReal.loads q 0) (hM : 0 ≤ M) (hm : -M ≤ u)
    (hC : 0 < C) (hV : q.scale ≤ C*volume z.v)
    (hVhi : volume z.v ≤ C*q.scale) (href : q.scale ≤ C*volume ref.v)
    {W : ℝ} (i : Fin (r+2)) (hW : width z.v i ≤ W) :
    let E := energy (parts (r+2) d 2) u z.v u ref.v/q.scale
    let P := Saddle.sensitivity r M/(Saddle.lowerConstant r M*C)
    let K := max 1 (2*Saddle.lowerConstant r M*C^2*W)
    |exp (z.v i)-exp (ref.v i)| ≤ √(12*K^2/P*E) := by
  dsimp only
  let E := energy (parts (r+2) d 2) u z.v u ref.v/q.scale
  let P := Saddle.sensitivity r M/(Saddle.lowerConstant r M*C)
  let K := max 1 (2*Saddle.lowerConstant r M*C^2*W)
  let c := min 1 |z.v i-ref.v i|
  let b := (steps z.v i:ℝ)*|z.v i-ref.v i|
  let a := |exp (z.v i)-exp (ref.v i)|
  have hD := Saddle.lowerConstant_pos r M
  have hP : 0 < P := div_pos (Saddle.sensitivity_pos _ _) (mul_pos hD hC)
  have hW₀ : 0 ≤ W := (z.width_pos i).le.trans hW
  have hK : 1 ≤ K := le_max_left _ _
  have hQ := q.scale_pos
  have hE₀ : 0 ≤ energy (parts (r+2) d 2) u z.v u ref.v :=
    energy_nonneg (nonsingleton _ _) z.count z.neg z.count ref.neg
  have hE : 0 ≤ E := div_nonneg hE₀ hQ.le
  have hc : 0 ≤ c := le_min zero_le_one (abs_nonneg _)
  have hstep : (1:ℝ) ≤ steps z.v i := by exact_mod_cast steps_pos z.neg i
  have hb : |z.v i-ref.v i| ≤ b := le_mul_of_one_le_left (abs_nonneg _) hstep
  have hh := z.compare_energy_at z.count ref.neg hw hm i
  have he := square_truncated (z.support_pos M i).le hE₀ (abs_nonneg _) hb hh
  have hh' := (mul_le_mul_of_nonneg_right (support_radius z hw hm hC hV i) (sq_nonneg c)).trans he
  have hg : exp (ref.v i) ≤ K*exp (z.v i) := by
    have hbase : exp (ref.v i) ≤ width ref.v i-1 := by
      rw [← width_div ref.neg i]
      exact le_mul_of_one_le_right (exp_pos _).le (width_ge ref.neg _)
    have hOne : 0 ≤ width ref.v i-1 := sub_nonneg.mpr (width_ge ref.neg i)
    have hbound := (mul_le_mul hbase href hQ.le hOne).trans_eq
      (show (width ref.v i-1)*(C*volume ref.v) = C*((width ref.v i-1)*volume ref.v) by ring)
    have hbound' := hbound.trans (mul_le_mul_of_nonneg_left (ref.lower hw (neg_nonpos.mpr hM) i) hC.le)
    have hr : ActiveReal.loads q i ≤ 2*(exp (z.v i)*W)*(C*q.scale) := by
      have hh := z.upper i
      rw [← width_div z.neg i] at hh
      exact hh.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (exp_pos _).le) (by norm_num))
        hVhi z.volume_pos.le (by positivity))
    have hb : exp (ref.v i)*q.scale ≤ (C*Saddle.lowerConstant r M)*ActiveReal.loads q i :=
      hbound'.trans_eq (by ring)
    have h := hb.trans (mul_le_mul_of_nonneg_left hr (mul_nonneg hC.le hD.le))
    calc
      _ ≤ (2*Saddle.lowerConstant r M*C^2*W)*exp (z.v i) := by
        apply le_of_mul_le_mul_right _ hQ
        linarith only [h]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le
  have hmax := max_le (le_mul_of_one_le_left (exp_pos (z.v i)).le hK) hg
  have ha : a ≤ K*exp (z.v i)*c := (exp_distance_min).trans
    (mul_le_mul_of_nonneg_right hmax hc)
  have hsq : a^2 ≤ K^2*(exp (z.v i)*c^2) := by
    have hz : exp (z.v i)^2 ≤ exp (z.v i) :=
      (mul_le_of_le_one_right (exp_pos _).le (exp_le_one_iff.mpr (z.neg i).le)).trans_eq'
        (pow_two _).symm
    have hh := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [mul_pow,mul_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz (sq_nonneg K)) (sq_nonneg c) |>.trans_eq (by ring))
  have hbound : exp (z.v i)*c^2 ≤ 12*E/P := by
    apply (le_div_iff₀ hP).2
    apply le_of_mul_le_mul_right _ hQ
    unfold E
    field_simp
    linarith only [hh']
  change a ≤ √_
  apply (le_sqrt (abs_nonneg _) (by positivity)).2
  exact hsq.trans ((mul_le_mul_of_nonneg_left hbound (sq_nonneg K)).trans_eq (by ring))

end
end Foulkes.FixedScale.Transition.ActiveGapReal
