import Foulkes.FixedScale.LargeBox.Loss

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Foulkes.Finite Real
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d)

/-- The count radius times a uniform lower bound on the product of spatial
radii, and the odds scale of a single letter. -/
def floorMass := exp (z.u - cost x z.v/n)
def odds (_ : Saddle x n d) (i : Fin (r+2)) := weight x i.succ/(weight x i.succ + n)
def width (i : Fin (r+2)) := max 2 (z.cap i + 1)

theorem floorMass_pos : 0 < z.floorMass := exp_pos _
theorem odds_pos (i : Fin (r+2)) : 0 < z.odds i :=
  div_pos (weight_pos x _) (add_pos (weight_pos _ _) z.n_pos)

theorem odds_le (i : Fin (r+2)) : z.odds i ≤ exp (z.v i.succ) :=
  (div_le_iff₀ (add_pos (weight_pos _ _) z.n_pos)).2
    (ColorMove.load_le z.eqs z.size z.d_pos _ (Fin.succ_ne_zero _) (z.v_nonpos _))

theorem odds_le_one (i : Fin (r+2)) : z.odds i ≤ 1 := (z.odds_le i).trans (z.le_one _)

theorem pack_floor (k : z.Index) :
    z.floorMass ≤ exp (affineColorLog (z.pack k) z.u z.v) := by
  apply exp_le_exp.mpr
  refine le_trans (sub_le_sub_left (div_le_div_of_nonneg_left z.cost_nonneg z.n_pos ?_) _) (z.pack_log_bound k)
  linarith [z.n_pos]

theorem floor_weight {C : ℝ} (hC : 1 ≤ C) (ha : r+3 ≤ x.a)
    (hn : (n:ℝ) ≤ C*x.a) (hw : 2 ≤ x.volumeRatio) :
    x.a * exp (-bound r) / (1+4*C)^(r+2) ≤ (Fintype.card z.Index:ℝ) * z.floorMass := by
  have hc := zero_lt_one.trans_le hC
  have hv : 0 < x.volumeRatio := by linarith
  have he : x.volumeRatio*x.a = x.box := div_mul_cancel₀ _ x.a_pos.ne'
  have hcost := (div_le_iff₀ z.n_pos).mpr (by
    rw [mul_comm _ (n:ℝ)]
    exact z.trial_bound hw he.ge : cost x z.v ≤ (z.u + log x.volumeRatio + bound r)*n)
  have h : exp (-bound r) ≤ x.volumeRatio * z.floorMass := by
    unfold floorMass
    rw [← exp_log hv,← exp_add,exp_le_exp]
    linarith only [hcost]
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ (x.a:ℝ)*(x.volumeRatio*z.floorMass) := mul_le_mul_of_nonneg_left h x.a_pos.le
    _ = x.box*z.floorMass := by rw [← mul_assoc,mul_comm _ x.volumeRatio,he]
    _ ≤ _ := by
      rw [mul_comm _ ((1+4*C)^(r+2)),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (z.box_card hC ha hn) z.floorMass_pos.le

theorem half_room (k : z.Index) {j : ℕ} (hj : 2*j ≤ d) : j ≤ (z.pack k).val 0 := by
  have hz := z.size
  rw [Fin.sum_univ_succ] at hz
  have hn := z.n_pos
  have hu : ((∑ i, (k i).val:ℕ):ℝ) ≤ (d:ℝ)/2 := by
    rw [Nat.cast_sum]
    refine (sum_le_sum (s:=univ) (fun i _ => z.index_bound k i)).trans ?_
    rw [← sum_div,div_le_iff₀ (by positivity)]
    linarith only [hz,weight_pos x 0]
  have h : 2*(∑ i, (k i).val) ≤ d := by
    exact_mod_cast (show (2:ℝ)*((∑ i, (k i).val:ℕ):ℝ) ≤ d by linarith)
  change j ≤ d-∑ i, (k i).val
  omega

theorem pack_room (k : z.Index) (i : Fin (r+2)) {j : ℕ} (hj : j < z.width i) :
    j ≤ (z.pack k).val 0 := by
  have hn := z.n_pos
  have hrow := (single_le_sum (f:=weight x) (fun a _ => (weight_pos _ a).le)
    (mem_univ i.succ)).trans_eq z.size
  have hc : (z.cap i:ℝ) ≤ (d:ℝ)/2 := by
    refine (Nat.floor_le (div_nonneg (weight_pos x _).le (by positivity))).trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith only [hrow]
  have h₁ : 2*z.cap i ≤ d := by exact_mod_cast (show (2:ℝ)*z.cap i ≤ d by linarith)
  apply z.half_room
  have := x.a_ge_two
  have hd := z.hd
  unfold width at hj
  omega

def shifted (i : Fin (r+2)) {j : ℕ} (hj : j < z.width i) (k : z.Index) : Atom r d :=
  ColorMove.move 0 i.succ (Ne.symm (Fin.succ_ne_zero i)) j (z.pack k) (z.pack_room k i hj)

theorem shifted_injective (i : Fin (r+2)) {j : ℕ} (hj : j < z.width i) :
    Function.Injective (z.shifted i hj) :=
  fun _ _ h => z.pack_injective (ColorMove.injective h)

theorem shifted_log (i : Fin (r+2)) {j : ℕ} (hj : j < z.width i) (k : z.Index)
    (ψ : ℝ) (φ : Fin (r+3) → ℝ) (hφ : φ 0 = 0) :
    affineColorLog (z.shifted i hj k) ψ φ =
      affineColorLog (z.pack k) ψ φ + j*φ i.succ := by
  simp only [affineColorLog,shifted,ColorMove.sum_move,hφ,sub_zero,add_assoc]

theorem shifted_floor (i : Fin (r+2)) {j : ℕ} (hj : j < z.width i) (k : z.Index) :
    z.floorMass*z.odds i ≤ exp (affineColorLog (z.shifted i hj k) z.u z.v) := by
  have hf := z.pack_log_bound k
  rw [z.shifted_log i hj k z.u z.v z.eqs.1]
  rcases le_or_gt j (z.cap i) with h|h
  · have hcap : (j:ℝ) ≤ weight x i.succ/(2*n) :=
      (Nat.cast_le.mpr h).trans (Nat.floor_le (div_nonneg (weight_pos _ _).le (by positivity)))
    have hcost : weight x i.succ*(-z.v i.succ) ≤ cost x z.v :=
      single_le_sum (f:=fun t => weight x t*(-z.v t))
        (fun t _ => mul_nonneg (weight_pos _ _).le (neg_nonneg.mpr (z.v_nonpos _))) (mem_univ _)
    refine (mul_le_of_le_one_right z.floorMass_pos.le (z.odds_le_one _)).trans (exp_le_exp.mpr ?_)
    have hs := mul_le_mul_of_nonpos_right hcap (z.v_nonpos i.succ)
    have he := div_le_div_of_nonneg_right hcost (by positivity : (0:ℝ) ≤ 2*n)
    rw [mul_neg,neg_div, mul_div_right_comm] at he
    rw [show cost x z.v/(n:ℝ) = 2*(cost x z.v/(2*n)) by ring]
    linarith
  · have hj1 : j=1 := by unfold width at hj; omega
    rw [hj1,Nat.cast_one,one_mul,exp_add]
    exact mul_le_mul (z.pack_floor _) (z.odds_le _) (z.odds_pos _).le (exp_pos _).le

end
end Foulkes.FixedScale.LargeBox.Saddle
