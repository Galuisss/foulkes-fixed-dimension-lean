import Foulkes.FixedScale.LargeBox.Moment
import Foulkes.FixedScale.LargeBox.Pole

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Foulkes.Finite Real Color
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {C D ε A : ℝ}

/-- A common compactness condition for the two saddle regimes. -/
structure Regular (A : ℝ) : Prop where
  one : 1 ≤ A
  count : (n:ℝ) ≤ A*z.block
  pole : z.u ≤ -A⁻¹

theorem regular_of_bounds {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hn : (n:ℝ) ≤ C*x.a) (hblock : (x.a:ℝ)*L ≤ z.block) (hpole : R ≤ -z.u)
    (hA : 1 ≤ A) (hC : C/L ≤ A) (hR' : R⁻¹ ≤ A) : z.Regular A := by
  refine ⟨hA,hn.trans ?_,?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hblock (zero_le_one.trans hA))
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hL).mp hC) x.a_pos.le]
  · rw [le_neg]
    exact (inv_le_of_inv_le₀ hR hR').trans hpole

def largeScale (r : ℕ) (C : ℝ) := max 1 (C/(exp (-bound r)/(1+4*C)^(r+2)))

theorem regular_large (hC : 1 < C) (ha : r+3 ≤ x.a) (hn : (n:ℝ) ≤ C*x.a)
    (hw : 2 ≤ x.volumeRatio) (hg : exp (gaugeBound r C+1) ≤ x.volumeRatio) :
    z.Regular (largeScale r C) := by
  have hc := zero_lt_one.trans hC
  have hh := (abs_le.mp (z.gauge hC.le ha hn hw)).2
  have hlog := (le_log_iff_exp_le ((exp_pos _).trans_le hg)).mpr hg
  refine z.regular_of_bounds (L:=exp (-bound r)/(1+4*C)^(r+2)) (R:=1)
    (by positivity) zero_lt_one hn ?_ (by linarith only [hh,hlog])
    (le_max_left _ _) (le_max_right _ _) (by rw [inv_one]; exact le_max_left _ _)
  rw [← mul_div_assoc]
  exact z.floor_weight hC.le ha hn hw

def colorFloor (r : ℕ) (C D ε : ℝ) :=
  ε * exp (-countBound r C D) / (1+4*C)^(r+2)

def colorPole (r : ℕ) (C D ε : ℝ) :=
  exp (-(max 1 (slopeBound r C D ε)*(1+C)))

def colorScale (r : ℕ) (C D ε : ℝ) :=
  max 1 (max (C/colorFloor r C D ε) (colorPole r C D ε)⁻¹)

theorem regular_color (hC : 1 < C) (hε : 0 < ε) (ha : r+3 ≤ x.a)
    (hn : (n:ℝ) ≤ C*x.a) (hb : (x.b:ℝ) ≤ C*x.a)
    (hm : ε*x.a*x.b ≤ x.m) (hl : ε*x.a ≤ x.k) (hk : x.k ≤ D*x.a) :
    z.Regular (colorScale r C D ε) := by
  have hc := zero_lt_one.trans hC
  have hvs : x.box ≤ scaleBound r C D*x.a :=
    (volume hC hb hk).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) x.a_pos.le)
  have hcost := z.trial_bound (le_max_left _ _) hvs
  have hr : exp (-countBound r C D) ≤ z.floorMass := by
    have he : cost x z.v/n ≤ z.u + log (scaleBound r C D) + bound r :=
      (div_le_iff₀ z.n_pos).mpr (hcost.trans_eq (mul_comm _ _))
    apply exp_le_exp.mpr
    unfold countBound
    linarith only [he]
  have hbox : (x.a:ℝ)*ε ≤ x.box := by
    refine le_trans ?_ x.m_div_a_le_box
    rw [le_div_iff₀ x.a_pos]
    have h : (x.a:ℝ) ≤ x.b := by exact_mod_cast x.a_le_b
    linarith only [hm,mul_le_mul_of_nonneg_left h (mul_nonneg hε.le x.a_pos.le)]
  have ht := (controls z hC hε ha hn hb hm hl hk).2.1
  refine z.regular_of_bounds (L:=colorFloor r C D ε) (R:=colorPole r C D ε)
    (by unfold colorFloor; positivity) (exp_pos _) hn ?_
    (z.pole_bound hn (le_max_left _ _) (ht.trans (le_max_right _ _)))
    (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
  rw [colorFloor,← mul_div_assoc,← mul_assoc,div_le_iff₀ (by positivity)]
  unfold block
  rw [mul_comm _ ((1+4*C)^(r+2)),← mul_assoc]
  exact mul_le_mul (hbox.trans (z.box_card hC.le ha hn)) hr (exp_pos _).le (by positivity)

end
end Foulkes.FixedScale.LargeBox.Saddle
