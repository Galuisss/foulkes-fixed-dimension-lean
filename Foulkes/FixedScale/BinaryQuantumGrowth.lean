import Foulkes.FixedScale.BinaryDifference

namespace Foulkes.FixedScale

private theorem exp_decay_sub_one_ratio_lower {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ 4*v) :
    (1-Real.exp (-u))/4 ≤ 1-Real.exp (-v) := by
  let q := Real.exp (-u/4)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hu])
  have hq₂ : q^2 ≤ 1 := pow_le_one₀ hq hq₁
  have hq₃ : q^3 ≤ 1 := pow_le_one₀ hq hq₁
  have hm := mul_le_mul_of_nonneg_left (show 1+q+q^2+q^3 ≤ 4 by
    linarith only [hq₁,hq₂,hq₃]) (sub_nonneg.mpr hq₁)
  have hq₄ : q^4 = Real.exp (-u) := by
    unfold q
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have hExp : Real.exp (-v) ≤ q := Real.exp_le_exp.mpr (by linarith only [huv])
  have he : (1-q)*(1+q+q^2+q^3) = 1-q^4 := by ring
  rw [he,hq₄] at hm
  linarith only [hm,hExp]

/-- The numerator from one additional color-one box, combined with
the change in the zero-color factor, supplies a factor of the scale. -/
theorem binaryQuantum_growth_lower {β x y z M B E : ℝ}
    (hβ : 0 ≤ β) (hM : 0 < M) (hz : M ≤ z) (hx : z ≤ 4*x) (hy : z ≤ 4*y)
    (hB : 0 ≤ B) (hβM : β*M ≤ B) (hE : 0 ≤ E) (hgap : β*(z-x-y) ≤ E) :
    M*Real.exp (-E/2)/(16*(1+B)) ≤
      binaryQuantum β x*binaryQuantum β y/binaryQuantum β z := by
  have hz₀ := hM.trans_le hz
  have hx₀ : 0 < x := by linarith only [hz₀,hx]
  have hy₀ : 0 < y := by linarith only [hz₀,hy]
  by_cases h₀ : β = 0
  · subst β
    simp only [binaryQuantum_zero]
    have h₁ : Real.exp (-E/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hE])
    have he : M*Real.exp (-E/2)/(16*(1+B)) ≤ M/16 := by
      calc
        _ ≤ M/(16*(1+B)) := div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_left h₁ hM.le).trans_eq (mul_one M)) (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left hM.le (by norm_num) (by linarith only [hB])
    refine he.trans ?_
    apply (le_div_iff₀ hz₀).2
    have hmul := mul_le_mul (show z/4 ≤ x by linarith only [hx])
      (show z/4 ≤ y by linarith only [hy]) (by positivity) hx₀.le
    have hzM := mul_le_mul_of_nonneg_right hz hz₀.le
    linarith only [hmul,hzM]
  · have hβ₀ : 0 < β := lt_of_le_of_ne hβ (Ne.symm h₀)
    let w (v : ℝ) := 1-Real.exp (-β*v)
    have hW (v : ℝ) (hv : 0 < v) : 0 < w v :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ₀) hv))
    have hQ (v : ℝ) : binaryQuantum β v = Real.exp (β*v/2)*w v/β := by
      simp only [binaryQuantum,thetaShape,ite_eq_right h₀,w,mul_div_assoc]
    have hRatio : binaryQuantum β x*binaryQuantum β y/binaryQuantum β z =
        Real.exp (-(β*(z-x-y))/2)*(w x*w y/w z)/β := by
      rw [hQ,hQ,hQ,show -(β*(z-x-y))/2=β*x/2+β*y/2-β*z/2 by ring,
        Real.exp_sub,Real.exp_add]
      field_simp [(hW z hz₀).ne']
    have hx' : w z/4 ≤ w x := by
      simpa only [w,neg_mul] using exp_decay_sub_one_ratio_lower (u := β*z) (v := β*x)
        (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left hx hβ])
    have hy' : w z/4 ≤ w y := by
      simpa only [w,neg_mul] using exp_decay_sub_one_ratio_lower (u := β*z) (v := β*y)
        (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_left hy hβ])
    have hProd : w z/16 ≤ w x*w y/w z := by
      apply (le_div_iff₀ (hW z hz₀)).2
      have h := mul_le_mul hx' hy' (div_nonneg (hW z hz₀).le (by norm_num)) (hW x hx₀).le
      linarith only [h]
    have hwmax : β*z/(1+β*z) ≤ w z := by
      have hE₁ := Real.add_one_le_exp (β*z)
      have hp : 1+β*z ≤ Real.exp (β*z) := by linarith only [hE₁]
      have h := one_div_le_one_div_of_le (by positivity : 0 < 1+β*z) hp
      unfold w
      rw [neg_mul,Real.exp_neg,inv_eq_one_div]
      have he : β*z/(1+β*z) = 1-1/(1+β*z) := by field_simp; ring
      rw [he]
      exact sub_le_sub_left h 1
    have hScale : M/(1+B) ≤ w z/β := by
      apply (le_div_iff₀ hβ₀).2
      have hR : M/(1+B) ≤ z/(1+β*z) := by
        calc
          _ ≤ M/(1+β*M) := div_le_div_of_nonneg_left hM.le (by positivity) (by linarith only [hβM])
          _ ≤ _ := by
            apply (div_le_div_iff₀ (by positivity) (by positivity)).2
            nlinarith only [hz]
      refine le_trans ?_ hwmax
      rw [mul_comm _ β,← mul_div_assoc]
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hR hβ
    have hTilt : Real.exp (-E/2) ≤ Real.exp (-(β*(z-x-y))/2) :=
      Real.exp_le_exp.mpr (by linarith only [hgap])
    have hW' : 0 ≤ w z/16 := div_nonneg (hW z hz₀).le (by norm_num)
    have h := mul_le_mul hTilt hProd hW' (Real.exp_pos _).le
    rw [hRatio]
    calc
      _ = Real.exp (-E/2)*(M/(1+B))/16 := by field_simp
      _ ≤ Real.exp (-E/2)*(w z/β)/16 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hScale (Real.exp_pos _).le) (by norm_num)
      _ = (Real.exp (-E/2)*(w z/16))/β := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h hβ

/-- On either binary scale the combined numerator-and-zero-color
factor is bounded above by a constant times the scale. -/
theorem binaryQuantum_growth_upper {β x y z M A b E : ℝ}
    (hβ : 0 ≤ β) (hM : 0 < M) (hA : 0 < A) (hb : 0 < b) (hE : 0 ≤ E)
    (hx : 0 < x) (hy : 0 < y) (hxz : x ≤ z) (hyz : y ≤ z)
    (hshift : β*(x+y-z) ≤ E) (hscale : x ≤ A*M ∨ b ≤ β*M) :
    binaryQuantum β x*binaryQuantum β y/binaryQuantum β z ≤
      Real.exp (E/2)*max A (1/b)*M := by
  have hz := hx.trans_le hxz
  have hExp : 1 ≤ Real.exp (E/2) := Real.one_le_exp_iff.mpr (by positivity)
  by_cases hzero : β = 0
  · subst β
    simp only [binaryQuantum_zero]
    have hsmall : x ≤ A*M := hscale.resolve_right (by simpa only [zero_mul,not_le] using hb)
    calc
      _ ≤ x := (div_le_iff₀ hz).2 (mul_le_mul_of_nonneg_left hyz hx.le)
      _ ≤ A*M := hsmall
      _ ≤ _ := by
        have h := mul_le_mul hExp (le_max_left A (1/b)) hA.le (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right (by rwa [one_mul] at h) hM.le
  · have hβ₀ : 0 < β := lt_of_le_of_ne hβ (Ne.symm hzero)
    let w (v : ℝ) := 1-Real.exp (-β*v)
    have hW (v : ℝ) (hv : 0 < v) : 0 < w v :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ₀) hv))
    have hQ (v : ℝ) : binaryQuantum β v = Real.exp (β*v/2)*w v/β := by
      simp only [binaryQuantum,thetaShape,ite_eq_right hzero,w,mul_div_assoc]
    have hRatio : binaryQuantum β x*binaryQuantum β y/binaryQuantum β z =
        Real.exp (β*(x+y-z)/2)*(w x*w y/w z)/β := by
      rw [hQ,hQ,hQ,show β*(x+y-z)/2=β*x/2+β*y/2-β*z/2 by ring,
        Real.exp_sub,Real.exp_add]
      field_simp [(hW z hz).ne']
    have hmono : w y ≤ w z := by
      unfold w
      exact sub_le_sub_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hyz (neg_nonpos.mpr hβ))) 1
    have hProd : w x*w y/w z ≤ w x :=
      (div_le_iff₀ (hW z hz)).2 (mul_le_mul_of_nonneg_left hmono (hW x hx).le)
    have w_nonneg : 0 ≤ w x*w y/w z := div_nonneg (mul_nonneg (hW x hx).le (hW y hy).le) (hW z hz).le
    have hShape : (w x*w y/w z)/β ≤ max A (1/b)*M := by
      refine (div_le_div_of_nonneg_right hProd hβ).trans ?_
      rcases hscale with hsmall | hlarge
      · have hL : w x ≤ β*x := by
          unfold w
          linarith only [Real.add_one_le_exp (-β*x)]
        calc
          _ ≤ (β*x)/β := div_le_div_of_nonneg_right hL hβ
          _ = x := by field_simp
          _ ≤ _ := hsmall.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM.le)
      · have hL : w x ≤ 1 := by unfold w; exact sub_le_self _ (Real.exp_pos _).le
        calc
          _ ≤ 1/β := div_le_div_of_nonneg_right hL hβ
          _ ≤ M/b := by
            apply (div_le_div_iff₀ hβ₀ hb).2
            simpa only [one_mul,mul_comm M β] using hlarge
          _ = (1/b)*M := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hM.le
    rw [hRatio,mul_div_assoc]
    have hExp' := Real.exp_le_exp.mpr (show β*(x+y-z)/2 ≤ E/2 by linarith only [hshift])
    exact (mul_le_mul hExp' hShape (div_nonneg w_nonneg hβ) (Real.exp_pos _).le).trans_eq (by ring)

end Foulkes.FixedScale
