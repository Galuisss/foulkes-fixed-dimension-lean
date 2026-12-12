import Foulkes.FixedScale.Color.Discrete

namespace Foulkes.FixedScale.Color
open Real Finset Foulkes.Finite LargeBox
noncomputable section
variable {r n d : ℕ} {x : Configuration r} {C D ε W T Θ : ℝ}

def first (r : ℕ) := Fin.succ (0 : Fin (r+2))
def second (r : ℕ) := Fin.succ (Fin.succ (0 : Fin (r+1)))

theorem volume (hC : 1 < C) (hb : (x.b:ℝ) ≤ C*x.a) (hk : x.k ≤ D*x.a) :
    x.box ≤ ((1+C)*(1+D)^(r+1))*x.a := by
  have hp := x.a_pos
  have hu : (1 + x.m/x.a) ≤ (1+C)*x.a := by
    have hm : x.m/x.a ≤ x.b := (div_le_iff₀ hp).mpr (by
      linarith [x.two_m_le,show 0 ≤ x.m by unfold Configuration.m; positivity])
    have ha : (2:ℝ) ≤ x.a := by exact_mod_cast x.a_ge_two
    linarith
  have hl (i : Fin (r+1)) : 1 + (x.rows i.succ.succ:ℝ)/x.a ≤ 1+D := by
    have he : (x.rows i.succ.succ:ℝ) ≤ x.k := by
      exact_mod_cast x.sorted (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr (Fin.zero_le i)))
    exact add_le_add le_rfl ((div_le_iff₀ hp).mpr (he.trans hk))
  have hs := prod_le_prod₀ (s:=univ) (fun i _ => by positivity) (fun i _ => hl i)
  rw [prod_const,card_univ,Fintype.card_fin] at hs
  rw [x.box_split,mul_right_comm _ _ (x.a:ℝ)]
  exact mul_le_mul hu hs (by positivity) (by have := zero_lt_one.trans hC; positivity)

def scaleBound (r : ℕ) (C D : ℝ) := max 2 ((1+C)*(1+D)^(r+1))
def countBound (r : ℕ) (C D : ℝ) := log (scaleBound r C D) + bound r
def slopeBound (r : ℕ) (C D ε : ℝ) := 2*C*countBound r C D / ε

theorem count_pos : 0 < countBound r C D := by
  have h : 2 ≤ scaleBound r C D := le_max_left _ _
  exact add_pos (log_pos (by linarith)) (by unfold bound; positivity)

theorem slope_pos (hC : 1 < C) (hε : 0 < ε) : 0 < slopeBound r C D ε :=
  div_pos (mul_pos (by linarith) count_pos) hε

theorem controls (z : Saddle x n d)
    (hC : 1 < C) (hε : 0 < ε) (ha : r+3 ≤ x.a)
    (hn : (n:ℝ) ≤ C*x.a) (hb : (x.b:ℝ) ≤ C*x.a)
    (hm : ε*x.a*x.b ≤ x.m) (hl : ε*x.a ≤ x.k) (hk : x.k ≤ D*x.a) :
    -countBound r C D ≤ z.u ∧ tilt z.v * x.a ≤ slopeBound r C D ε ∧
    -slopeBound r C D ε ≤ z.v (second r) := by
  let t := countBound r C D
  have ht : 0 < t := count_pos
  have hb' : x.box ≤ scaleBound r C D * x.a :=
    (volume hC hb hk).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) x.a_pos.le)
  have hc : cost x z.v ≤ (n:ℝ)*(z.u+t) := by
    unfold t countBound
    rw [← add_assoc]
    exact z.trial_bound (le_max_left _ _) hb'
  have hu := nonneg_of_mul_nonneg_right (z.cost_nonneg.trans hc) z.n_pos
  have hcost : cost x z.v ≤ C*x.a*t := hc.trans
    (mul_le_mul hn (add_le_of_nonpos_left z.data.1.le) hu (z.n_pos.le.trans hn))
  have hrow (i) : ((x.rows i:ℝ)+1)/2 * (-z.v i) ≤ C*x.a*t :=
    (mul_le_mul_of_nonneg_right (half_le_weight x ha i) (neg_nonneg.mpr (z.v_nonpos i))).trans
      ((single_le_sum (f:=fun i => weight x i*(-z.v i)) (fun i _ =>
        mul_nonneg (weight_pos x i).le (neg_nonneg.mpr (z.v_nonpos i))) (mem_univ _)).trans hcost)
  have he : ε*x.a*x.a ≤ x.m := (mul_le_mul_of_nonneg_left
    (show (x.a:ℝ) ≤ x.b by exact_mod_cast x.a_le_b) (mul_nonneg hε.le x.a_pos.le)).trans hm
  have h₂ : ε*x.a*x.a ≤ (x.rows (first r):ℝ)+1 := he.trans (le_add_of_nonneg_right zero_le_one)
  have h₃ : ε*x.a ≤ (x.rows (second r):ℝ)+1 := hl.trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨by change -t ≤ _; linarith only [hu],?_,?_⟩
  · rw [slopeBound,le_div_iff₀ hε]
    apply le_of_mul_le_mul_right _ x.a_pos
    change -z.v (first r) * (x.a:ℝ) * ε * x.a ≤ 2*C*t*x.a
    linarith only [mul_le_mul_of_nonneg_right h₂ (neg_nonneg.mpr (z.v_nonpos (first r))),hrow (first r)]
  · rw [neg_le, slopeBound,le_div_iff₀ hε]
    apply le_of_mul_le_mul_right _ x.a_pos
    change _ ≤ 2*C*t*x.a
    linarith only [mul_le_mul_of_nonneg_right h₃ (neg_nonneg.mpr (z.v_nonpos (second r))),hrow (second r)]

end
end Foulkes.FixedScale.Color
