import Foulkes.FixedScale.Color.Radius

namespace Foulkes.FixedScale.Color
open Real Finset Foulkes.Finite LargeBox
noncomputable section
variable {r : ℕ} {x : Configuration r} {C T Θ δ K q θ : ℝ}

def massScale (δ : ℝ) := 1+(1-exp (-δ))⁻¹
def minDensity (C T Θ : ℝ) := exp (-T-Θ-C-Θ*C)
def rate (C T Θ δ : ℝ) :=
  exp (-3*(Θ*massScale δ*C)) / (massScale δ)^2 * minDensity C T Θ ^ 2 / 2

theorem massScale_pos (hδ : 0 < δ) : 0 < massScale δ := by
  have h : 0 < 1-exp (-δ) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  unfold massScale
  positivity

theorem rate_pos (C T Θ : ℝ) (hδ : 0 < δ) : 0 < rate C T Θ δ := by
  have := massScale_pos hδ
  unfold rate minDensity
  positivity

theorem mass_upper {b : ℝ} (hb : 0 < b) (hδ : 0 < δ) (hq : q ≤ -δ) (ht : 0 ≤ θ) :
    b + binaryPressureMass b q θ ≤ massScale δ * b := by
  have hn : -δ < 0 := neg_neg_of_pos hδ
  have hi := binaryDensity_intervalIntegrable hb.le
    (lt_min (hq.trans_lt hn) ((hq.trans_lt hn).trans_le (mul_nonneg ht hb.le)))
  have h := intervalIntegral.integral_mono_on hb.le hi (intervalIntegrable_const (c:=(1-exp (-δ))⁻¹))
    (fun y hy => (density_le ((sub_le_self _ (mul_nonneg ht hy.1)).trans hq) hn).trans (by
      rw [binaryDensity,← one_div]
      exact div_le_div_of_nonneg_right (exp_lt_one_iff.mpr hn).le
        (sub_nonneg.mpr (exp_lt_one_iff.mpr hn).le)))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  unfold massScale binaryPressureMass
  linarith

theorem error_bound {a b : ℝ} (ha : 0 < a) (hab : a < b) (ht : 0 ≤ θ) (hΘ : θ*a ≤ Θ)
    (hδ : 0 < δ) :
    (shift θ a b + θ*(b-a))*tailBound r δ ≤
      (b-a)/a*((1+Θ)*tailBound r δ) := by
  have h : 0 < 1-exp (-δ) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have h' : 0 < 1-exp (-δ/2) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by unfold tailBound; positivity)
  have hs : θ*(b-a) ≤ (b-a)/a*Θ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left hΘ (sub_nonneg.mpr hab.le)]
  linarith only [hs,shift_upper ha hab ht]

theorem rate_bound {a b m : ℝ} (ha : 0 < a) (hab : a < b)
    (hδ : 0 < δ) (hm : b * minDensity C T Θ ≤ m) :
    rate C T Θ δ * (b-a) ≤
      exp (-3*(Θ*massScale δ*C)) / (massScale δ*b)^2 * (b-a) * m^2 / 2 := by
  have hb := ha.trans hab
  have hp := massScale_pos hδ
  have ht : 0 < minDensity C T Θ := exp_pos _
  calc
    _ = exp (-3*(Θ*massScale δ*C)) / (massScale δ*b)^2 * (b-a) *
        (b*minDensity C T Θ)^2 / 2 := by unfold rate; field_simp
    _ ≤ _ := by have := sub_pos.mpr hab; gcongr

/-- At the target minimum all terms except the joint integral now give
a gain linear in the degree gap, with an explicit order 1/a correction. -/
theorem pressure_gain (hC : 1 < C) (hab : x.a < x.b) (hb : (x.b:ℝ) ≤ C*x.a)
    (hδ : 0 < δ) (hu : -T ≤ (tgt x).u) (ht : tilt (tgt x).v*x.a ≤ Θ)
    (h₃ : -Θ ≤ (tgt x).v (second r))
    (hv : ∀ i : Fin (r+1), (tgt x).v i.succ.succ ≤ -δ) :
    rate C T Θ δ * ((x.b:ℝ)-x.a) ≤ (tgt x).exponent - (src x).exponent +
      ((x.b:ℝ)-x.a)/x.a*((1+Θ)*tailBound (r+1) δ) := by
  let z := tgt x
  let θ := tilt z.v
  let u := shift θ x.a x.b
  have hc := zero_lt_one.trans hC
  have ha := x.a_pos
  have hlt : (x.a:ℝ) < x.b := by exact_mod_cast hab
  have hb' := ha.trans hlt
  have hθ : 0 ≤ θ := tilt_nonneg z
  have hθb : θ*x.b ≤ Θ*C := by
    linarith only [mul_le_mul_of_nonneg_left hb hθ,mul_le_mul_of_nonneg_right ht hc.le]
  have hu₀ : 0 ≤ u := shift_nonneg ha hlt.le
  have hu₁ : u ≤ C := (shift_upper ha hlt hθ).trans ((div_le_iff₀ ha).mpr (by linarith))
  have hp : parameter z.u z.v (single r 1) = z.u+z.v (second r) := by simp
  let q := parameter z.u z.v (single r 1) - u
  have hq : q ≤ -δ := by
    have h : z.v (second r) ≤ -δ := hv 0
    unfold q; rw [hp]
    linarith only [h,z.data.1,hu₀]
  let m := binaryPressureMass x.b q θ
  have hlow : x.b * minDensity C T Θ ≤ m := by
    refine le_trans ?_ (mass_lower hb' hθ (hq.trans_lt (neg_neg_of_pos hδ)))
    apply mul_le_mul_of_nonneg_left _ hb'.le
    apply exp_le_exp.mpr
    unfold q
    rw [hp]
    linarith only [hθb,hu₁,hu,h₃]
  have hM := mass_upper hb' hδ hq hθ
  have hB : |θ| * (massScale δ*x.b) ≤ Θ*massScale δ*C := by
    rw [abs_of_nonneg hθ]
    linarith only [mul_le_mul_of_nonneg_left hθb (massScale_pos hδ).le]
  have hunit : single r 1 ≠ 0 := by intro h; simpa using congrFun h 0
  have h := discrete_gain ha hlt hθ z.data.1 z.eqs.1 hδ hv
    (single_mem (show 1 ≤ x.b by omega)) hunit rfl hM hB
  have hmin := (src x).data.2.2 (z.u-u) (sub_neg.mpr (z.data.1.trans_le hu₀)) z.v z.v_nonpos
  rw [objective_split,objective_split] at hmin
  change _ ≤ (point z.u z.v).objective x.b x.a (weight x) -
    (point (src x).u (src x).v).objective x.a x.b (weight x) + _
  rw [objective_split,objective_split]
  have herr := error_bound (r:=r+1) ha hlt hθ ht hδ
  have hrate := rate_bound ha hlt hδ hlow
  dsimp [q,m,θ,u,z] at *
  linarith only [h,hmin,herr,hrate]

end
end Foulkes.FixedScale.Color
