import Foulkes.Transition.ActiveShell.Bound

namespace Foulkes.FixedScale.Transition.ActiveShell

open Finset Real Spatial
noncomputable section

variable {k a b : ℕ} {v : Fin (k+1) → ℝ} {u : ℝ}

def shellEnvelope (v : Fin (k+1) → ℝ) (a b : ℕ) : ℝ :=
  ((b-a:ℕ):ℝ)*∏ i : Fin k, 4*width v i.succ

/-- The zeroth and width-normalized first moments share this scale. -/
def shellScale (v : Fin (k+1) → ℝ) (a b : ℕ) : ℝ :=
  1 + (b-a:ℕ) + shellEnvelope v a b*(1+(b:ℝ)/width v 0)

theorem shellEnvelope_nonneg (hv : ∀ i, v i < 0) : 0 ≤ shellEnvelope v a b := by
  unfold shellEnvelope
  exact mul_nonneg (Nat.cast_nonneg _)
    (prod_nonneg fun i _ => mul_nonneg (by norm_num) (zero_le_one.trans (width_ge hv i.succ)))

theorem shellScale_ge_one (hv : ∀ i, v i < 0) : 1 ≤ shellScale v a b := by
  have := shellEnvelope_nonneg (a:=a) (b:=b) hv
  have : 0 < width v 0 := zero_lt_one.trans_le (width_ge hv 0)
  unfold shellScale
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_right (by positivity))

theorem shellScale_ge_gap (hv : ∀ i, v i < 0) : ((b-a:ℕ):ℝ) ≤ shellScale v a b := by
  have he := shellEnvelope_nonneg (a:=a) (b:=b) hv
  have hw := zero_lt_one.trans_le (width_ge hv 0)
  unfold shellScale
  linarith only [mul_nonneg he (show 0 ≤ 1+(b:ℝ)/width v 0 by positivity)]

private theorem shellEnvelope_le_scale (hv : ∀ i, v i < 0) :
    shellEnvelope v a b ≤ shellScale v a b := by
  have he := shellEnvelope_nonneg (a:=a) (b:=b) hv
  have hw := zero_lt_one.trans_le (width_ge hv 0)
  unfold shellScale
  linarith only [le_mul_of_one_le_right he (le_add_of_nonneg_right
    (div_nonneg (Nat.cast_nonneg b) hw.le)),
    Nat.cast_nonneg (α:=ℝ) (b-a)]

private theorem shellEnvelope_mul_le_scale (hv : ∀ i, v i < 0) :
    shellEnvelope v a b*((b:ℝ)/width v 0) ≤ shellScale v a b := by
  unfold shellScale
  rw [mul_add,mul_one]
  linarith only [shellEnvelope_nonneg (a:=a) (b:=b) hv, Nat.cast_nonneg (α:=ℝ) (b-a)]

theorem exp_head_ge (hv : ∀ i, v i < 0) (hw : 2 ≤ width v 0) :
    1/2 ≤ exp (v 0) := by
  have hs := slack_pos hv 0
  change 2 ≤ (slack v 0)⁻¹ at hw
  rw [← one_div,le_div_iff₀ hs] at hw
  unfold slack at hw
  linarith

theorem exp_inflate_le (v : Fin (k+1) → ℝ) (i : Fin (k+1)) :
    exp (inflate v i) ≤ exp 1 * exp (v i) := by
  rw [inflate,exp_add,mul_comm (exp (v i))]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by unfold slack; linarith [exp_pos (v i)]))
    (exp_pos _).le

private theorem tailRatio_bound (hv : ∀ i, v i < 0) (hw : 2 ≤ width v 0) (i : Fin k) :
    tailRatio (inflate v) i ≤ 2*exp 1*exp (v i.succ) := by
  have h0 := exp_head_ge hv hw
  have h₀ : 1/2 ≤ exp (inflate v 0) := h0.trans
    (exp_le_exp.mpr (le_add_of_nonneg_right (half_pos (slack_pos hv 0)).le))
  unfold tailRatio
  apply (div_le_iff₀ (exp_pos _)).mpr
  exact (exp_inflate_le v i.succ).trans (by
    nlinarith only [mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 2*exp 1*exp (v i.succ) by positivity)])

theorem tailRatio_gap (hv : ∀ i, v i < 0) (hw : ∀ i : Fin k, 4*width v i.succ ≤ width v 0)
    (i : Fin k) :
    slack v i.succ / 4 ≤ 1-tailRatio (inflate v) i := by
  have hs₀ := slack_pos hv 0
  have hsi := slack_pos hv i.succ
  have hh := hw i
  change 4*(slack v i.succ)⁻¹ ≤ (slack v 0)⁻¹ at hh
  have hslack : slack v 0 ≤ slack v i.succ/4 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
    have h : (4:ℝ) / slack v i.succ ≤ 1 / slack v 0 := by simpa [div_eq_mul_inv] using hh
    have h' := (div_le_div_iff₀ hsi hs₀).mp h
    linarith only [h']
  have hinfl : slack (inflate v) 0 ≤ slack v 0 := by
    unfold slack
    apply sub_le_sub_left
    exact exp_le_exp.mpr (le_add_of_nonneg_right (half_pos hs₀).le)
  have hhalf : slack v i.succ ≤ 2*slack (inflate v) i.succ := slack_half (slack_le v i.succ)
  have hgap : slack v i.succ / 4 ≤ exp (inflate v 0) - exp (inflate v i.succ) := by
    unfold slack at hinfl hhalf hslack ⊢
    linarith only [hinfl,hhalf,hslack]
  rw [tailRatio,show 1-exp (inflate v i.succ)/exp (inflate v 0) =
      (exp (inflate v 0)-exp (inflate v i.succ))/exp (inflate v 0) by
        field_simp [(exp_pos (inflate v 0)).ne']]
  exact (le_div_iff₀ (exp_pos _)).mpr
    ((mul_le_of_le_one_right (div_nonneg hsi.le (by norm_num : (0:ℝ) ≤ 4))
      (exp_le_one_iff.mpr (inflate_neg hv 0).le)).trans hgap)

theorem tailRatio_lt_one (hv : ∀ i, v i < 0) (hw : ∀ i : Fin k, 4*width v i.succ ≤ width v 0)
    (i : Fin k) : tailRatio (inflate v) i < 1 :=
  sub_pos.mp ((div_pos (slack_pos hv _) (by norm_num)).trans_le (tailRatio_gap hv hw i))

private theorem shellMass_le (hv : ∀ i, v i < 0) (hu : u ≤ 0)
    (hw : ∀ i : Fin k, 4*width v i.succ ≤ width v 0) :
    shellMass (inflate v) a b u ≤ shellEnvelope v a b := by
  have ht (i : Fin k) : (1-tailRatio (inflate v) i)⁻¹ ≤ 4*width v i.succ := by
    exact (inv_anti₀ (div_pos (slack_pos hv _) (by norm_num)) (tailRatio_gap hv hw i)).trans_eq
      (by rw [inv_div,div_eq_mul_inv]; rfl)
  have hvol : 0 ≤ tailVolume (inflate v) :=
    prod_nonneg fun i _ => inv_nonneg.mpr (sub_pos.mpr (tailRatio_lt_one hv hw i)).le
  have hp : tailVolume (inflate v) ≤ ∏ i : Fin k, 4*width v i.succ :=
    prod_le_prod₀ (fun i _ => inv_nonneg.mpr (sub_pos.mpr (tailRatio_lt_one hv hw i)).le)
      (fun i _ => ht i)
  have hp₀ : exp (inflate v 0)^(a+1) ≤ 1 :=
    pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr (inflate_neg hv 0).le)
  have he := mul_le_mul (exp_le_one_iff.mpr hu) hp₀
    (pow_nonneg (exp_pos _).le _) zero_le_one
  unfold shellMass shellEnvelope
  rw [mul_assoc _ (exp u),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hvol (by simpa using he)).trans hp)
    (Nat.cast_nonneg _)

theorem countMoment_le (hv : ∀ i, v i < 0) (hu : u ≤ 0)
    (hw : ∀ i : Fin k, 4*width v i.succ ≤ width v 0) :
    countMoment v a b u ≤ ((k:ℝ)+3)*shellScale v a b := by
  have ht (i : Fin (k+1)) : exp (u+inflate v i) ≤ 1 :=
    exp_le_one_iff.mpr (add_nonpos hu (inflate_neg hv i).le)
  have hsum : (∑ i : Fin (k+1), exp (u+inflate v i)) ≤ (k:ℝ)+1 := by
    simpa using sum_le_sum (s:=univ) (fun i _ => ht i)
  have hT := shellScale_ge_one (a:=a) (b:=b) hv
  have hM := (shellMass_le (a:=a) (b:=b) hv hu hw).trans (shellEnvelope_le_scale hv)
  unfold countMoment
  linarith only [exp_le_one_iff.mpr hu, hsum,hM,mul_le_mul_of_nonneg_left hT
    (show 0 ≤ (k:ℝ)+2 by positivity)]

theorem letterMoment_div_width_le (hv : ∀ i, v i < 0) (hu : u ≤ 0)
    (h0 : 2 ≤ width v 0) (hw : ∀ i : Fin k, 4*width v i.succ ≤ width v 0) (i : Fin (k+1)) :
    letterMoment v a b u i/width v i ≤ 9*exp 1*shellScale v a b*exp (v i) := by
  have hwi := zero_lt_one.trans_le (width_ge hv i)
  have hs : exp (u+inflate v i)/width v i ≤ exp 1 * exp (v i) := by
    refine (div_le_self (exp_pos _).le (width_ge hv i)).trans ?_
    rw [exp_add]
    exact (mul_le_of_le_one_left (exp_pos _).le (exp_le_one_iff.mpr hu)).trans (exp_inflate_le v i)
  have hT := shellScale_ge_one (a:=a) (b:=b) hv
  have hM := shellMass_le (a:=a) (b:=b) hv hu hw
  unfold letterMoment
  rw [add_div]
  cases i using Fin.cases with
  | zero =>
    change _ + shellMass (inflate v) a b u*(b:ℝ)/width v 0 ≤ _
    rw [mul_div_assoc]
    have hfirst := (mul_le_mul_of_nonneg_right hM (div_nonneg (Nat.cast_nonneg b) hwi.le)).trans
      (shellEnvelope_mul_le_scale hv)
    have hh : shellScale v a b ≤ 2*shellScale v a b*exp (v 0) := by
      have := mul_le_mul_of_nonneg_left (exp_head_ge hv h0)
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (zero_le_one.trans hT))
      linarith only [this]
    have he := one_le_exp_iff.mpr (by norm_num : 0 ≤ (1:ℝ))
    nlinarith only [hs,hfirst,hh,exp_pos (v (0:Fin (k+1))),exp_pos (1:ℝ),
      mul_le_mul_of_nonneg_right hT (mul_nonneg (exp_pos 1).le (exp_pos (v 0)).le),
      mul_le_mul_of_nonneg_right he
        (mul_nonneg (zero_le_one.trans hT) (exp_pos (v 0)).le)]
  | succ j =>
    change _ + shellMass (inflate v) a b u *
      (tailRatio (inflate v) j/(1-tailRatio (inflate v) j))/width v j.succ ≤ _
    have hq : 0 ≤ tailRatio (inflate v) j := by unfold tailRatio; positivity
    have hd := div_pos (slack_pos hv j.succ) (by norm_num : (0:ℝ)<4)
    have hb : tailRatio (inflate v) j/(1-tailRatio (inflate v) j) ≤
        8*exp 1*exp (v j.succ)*width v j.succ := by
      refine (div_le_div_of_nonneg_left hq hd (tailRatio_gap hv hw j)).trans ?_
      rw [div_div_eq_mul_div]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (tailRatio_bound hv h0 j)
        (by norm_num : (0:ℝ) ≤ 4)) (slack_pos hv j.succ).le).trans_eq (by
          change _ = _ * (slack v j.succ)⁻¹
          rw [div_eq_mul_inv]
          ring)
    have hle : shellScale v a b*(8*exp 1*exp (v j.succ)*width v j.succ)/width v j.succ =
        8*exp 1*shellScale v a b*exp (v j.succ) := by
      field_simp [hwi.ne']
    have hh := div_le_div_of_nonneg_right (mul_le_mul
      (hM.trans (shellEnvelope_le_scale hv)) hb (div_nonneg hq
        (sub_pos.mpr (tailRatio_lt_one hv hw j)).le) (zero_le_one.trans hT)) hwi.le
    rw [hle] at hh
    nlinarith only [hs,hh,
      mul_le_mul_of_nonneg_right hT (mul_nonneg (exp_pos 1).le (exp_pos (v j.succ)).le)]

end
end Foulkes.FixedScale.Transition.ActiveShell
