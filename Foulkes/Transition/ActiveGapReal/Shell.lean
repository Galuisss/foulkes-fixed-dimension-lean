import Foulkes.Transition.ActiveGapReal.Pressure

namespace Foulkes.FixedScale.Transition.ActiveGapReal

open Finset Real Spatial
noncomputable section

variable {r a b : ℕ} {u : ℝ} {v : Fin (r+2) → ℝ}

/-- The geometric sum over color ratios at the head radius. -/
def colorFactor (v : Fin (r+2) → ℝ) :=
  ∏ i : Fin (r+1), (1-exp (v i.succ-v 0))⁻¹

theorem colorFactor_pos (hc : ∀ i : Fin (r+1), v i.succ < v 0) : 0 < colorFactor v :=
  prod_pos fun i _ => inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (sub_neg.mpr (hc i))))

def largestShellWeight (a : ℕ) (u : ℝ) (v : Fin (r+2) → ℝ) :=
  exp (u+((a:ℝ)+1)*v 0)

private theorem geom_ratio_le {z : ℝ} (hz : 0 ≤ z) (hz₁ : z < 1) (g : ℕ) :
    (1-z^g)/(1-z) ≤ g := by
  have hEq : (1-z^g)/(1-z) = ∑ j ∈ range g,z^j := by
    rw [geom_sum_eq hz₁.ne]
    have h₁ : 1-z ≠ 0 := (sub_pos.mpr hz₁).ne'
    have h₂ : z-1 ≠ 0 := sub_ne_zero.mpr hz₁.ne
    field_simp [h₁,h₂]
    ring
  rw [hEq]
  exact (sum_le_sum (s:=range g) (fun j _ => pow_le_one₀ hz hz₁.le (n:=j))).trans_eq (by simp)

theorem finitePressure_shell_bound (ha : 1 ≤ a) (hab : a ≤ b)
    (hu : u ≤ 0) (hv : v 0 < 0) (hc : ∀ i : Fin (r+1), v i.succ < v 0) :
    finitePressure b u v-finitePressure a u v ≤
      min ((b-a:ℕ):ℝ) (width v 0) *
        (largestShellWeight a u v/(1-largestShellWeight a u v)) * colorFactor v := by
  have h := finitePressure_degree_bound ha hab hu hv hc
  dsimp only at h
  let x := exp (v 0)
  let z := exp u
  let W := largestShellWeight a u v
  have hx : 0 < x := exp_pos _
  have hx₁ : x < 1 := exp_lt_one_iff.mpr hv
  have hw : z*x^(a+1) = W := by
    unfold x z W largestShellWeight
    rw [exp_add,← exp_nat_mul,Nat.cast_succ]
  have hW₁ : W < 1 := by
    rw [← hw]
    exact (mul_le_of_le_one_left (pow_nonneg hx.le _) (exp_le_one_iff.mpr hu)).trans_lt
      (pow_lt_one₀ hx.le hx₁ (Nat.succ_ne_zero _))
  have hW : 0 ≤ W := (exp_pos _).le
  have hp : 0 < 1-W := sub_pos.mpr hW₁
  have hk : (1-x^(b-a))/(1-x) ≤ min ((b-a:ℕ):ℝ) (width v 0) := by
    refine le_min (geom_ratio_le hx.le hx₁ _) ?_
    unfold width
    rw [← one_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hx.le _)) (sub_pos.mpr hx₁).le
  change _ ≤ z*x^(a+1)*(1-x^(b-a))/((1-x)*(1-z*x^(a+1)))*_ at h
  rw [hw] at h
  refine h.trans ?_
  have he : W*(1-x^(b-a))/((1-x)*(1-W)) =
      ((1-x^(b-a))/(1-x))*(W/(1-W)) := by
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hk (div_nonneg hW hp.le)) (colorFactor_pos hc).le

theorem colorFactor_le_volume (hv : v 0 < 0)
    (hc : ∀ i : Fin (r+1), v i.succ ≤ 2*v 0) :
    colorFactor v ≤ (2:ℝ)^(r+1)*(volume v/width v 0) := by
  have he (i : Fin (r+1)) : v i.succ < 0 := by linarith only [hv,hc i]
  have h (i : Fin (r+1)) : (1-exp (v i.succ-v 0))⁻¹ ≤ 2*width v i.succ := by
    have ht := exp_le_exp.mpr (show v i.succ-v 0 ≤ v i.succ/2 by linarith only [hc i])
    have hp : 0 < 1-exp (v i.succ/2) := sub_pos.mpr
      (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (he i) (by norm_num)))
    refine (inv_anti₀ hp (sub_le_sub_left ht 1)).trans ?_
    have hd : (1-exp (v i.succ))/2 ≤ 1-exp (v i.succ/2) := by
      have hfac : exp (v i.succ) = exp (v i.succ/2)^2 := by
        rw [← exp_nat_mul]; congr 1; norm_num; ring
      rw [hfac]
      nlinarith only [sq_nonneg (1-exp (v i.succ/2))]
    have hg := sub_pos.mpr (exp_lt_one_iff.mpr (he i))
    exact (inv_anti₀ (div_pos hg (by norm_num)) hd).trans_eq (by rw [inv_div,width]; rfl)
  have hh := prod_le_prod₀ (s:=univ) (fun i _ =>
    inv_nonneg.mpr (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith only [hv,hc i]))))
    (fun i _ => h i)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hh
  unfold volume
  rw [Fin.prod_univ_succ, mul_comm (width v 0),mul_div_cancel_right₀ _
    (zero_lt_one.trans_le (width_ge (Fin.cases hv he) 0)).ne']
  exact hh

/-- The logarithmic lower bound on the zero-color count absorbs the
head exponential in every added shell. -/
theorem axis_absorbs_tail {s D δ : ℝ} (hu : u ≤ 0) (hv : v 0 < 0)
    (hδ : δ = 1-exp u) (hsmall : exp (u+((a:ℝ)+1)*v 0) ≤ 1/2)
    (hhead : 2*(-v 0) ≤ δ) (hgap : D ≤ (-v 0)*((a:ℝ)-s))
    (haxis : log (1-exp (u+((a:ℝ)+1)*v 0))-log (1-exp (u+2*v 0)) ≤ (-v 0)*s) :
    exp ((a:ℝ)*v 0) ≤ 4*δ*exp (-D) := by
  have ha : 0 < 1-exp (u+((a:ℝ)+1)*v 0) := by linarith only [hsmall]
  have hb : 0 < 1-exp (u+2*v 0) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by linarith only [hu,hv]))
  have hI := exp_le_exp.mpr (show log (1-exp (u+((a:ℝ)+1)*v 0))+v 0*s ≤
    log (1-exp (u+2*v 0)) by linarith only [haxis])
  rw [exp_add,exp_log ha,exp_log hb] at hI
  have ht : 1-exp (u+2*v 0) ≤ δ+2*(-v 0) := by
    rw [hδ,exp_add]
    have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (2*v 0)) (exp_pos u).le
    have he := mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr hu)
      (by linarith only [hv] : 0 ≤ 2*(-v 0))
    linarith only [hh,he]
  have hS : exp (v 0*s) ≤ 4*δ := by
    have hh := mul_le_mul_of_nonneg_right (by linarith only [hsmall] :
        (1:ℝ)/2 ≤ 1-exp (u+((a:ℝ)+1)*v 0)) (exp_pos (v 0*s)).le
    linarith only [hh,hI,ht,hhead]
  have hδ' : 0 ≤ δ := (mul_nonneg (by norm_num) (neg_nonneg.mpr hv.le)).trans hhead
  have hg : exp (v 0*((a:ℝ)-s)) ≤ exp (-D) := exp_le_exp.mpr (by linarith only [hgap])
  rw [show (a:ℝ)*v 0 = v 0*s+v 0*((a:ℝ)-s) by ring,exp_add]
  exact mul_le_mul hS hg (exp_pos _).le (by positivity)

/-- A pointwise estimate usable for the entire width tail at the
target point, without constructing a distant source saddle. -/
theorem tail_budget (ha : 1 ≤ a) (hab : a ≤ b) (hu : u ≤ 0) (hv : v 0 < 0)
    (hc : ∀ i : Fin (r+1), v i.succ < v 0) {D δ : ℝ}
    (hsmall : exp ((a:ℝ)*v 0) ≤ 1/2)
    (habsorb : exp ((a:ℝ)*v 0) ≤ 4*δ*exp (-D)) :
    finitePressure b u v-finitePressure a u v ≤
      8*min ((b-a:ℕ):ℝ) (width v 0)*colorFactor v*exp (-D)*δ := by
  have hp := finitePressure_shell_bound ha hab hu hv hc
  have hW : largestShellWeight a u v ≤ exp ((a:ℝ)*v 0) := exp_le_exp.mpr (by
    linarith only [hu,hv])
  have hh : 0 < 1-largestShellWeight a u v := by linarith only [hW,hsmall]
  have hq : largestShellWeight a u v/(1-largestShellWeight a u v) ≤ 8*δ*exp (-D) := by
    calc
      _ ≤ exp ((a:ℝ)*v 0)/(1/2) := div_le_div₀ (exp_pos _).le hW (by norm_num)
        (by linarith only [hW,hsmall])
      _ = exp ((a:ℝ)*v 0)*2 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right habsorb (by norm_num : (0:ℝ) ≤ 2)).trans_eq
        (by ring)
  have hm : 0 ≤ min ((b-a:ℕ):ℝ) (width v 0) :=
    le_min (Nat.cast_nonneg _) (inv_nonneg.mpr (sub_nonneg.mpr (exp_le_one_iff.mpr hv.le)))
  exact hp.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hq hm) (colorFactor_pos hc).le).trans_eq (by ring))

end
end Foulkes.FixedScale.Transition.ActiveGapReal
