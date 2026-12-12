import Foulkes.FixedScale.LargeBox.GapLower

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Foulkes.Finite Real ColorMove
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d)
    {A : ℝ} {i j : Fin (r+3)}

def secondConstant (r : ℕ) (A : ℝ) := max ((r+3:ℝ)^2) (powerBound r 2 A)
theorem secondConstant_pos : 0 < secondConstant r A :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

include z in
theorem top_weight : (d:ℝ)*n ≤ (r+3:ℝ)*weight x 0 := by
  have h := sum_le_sum (s:=univ) fun i _ => weight_sorted x (Fin.zero_le i)
  rw [z.size,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat] at h
  exact h

theorem span_odds (i : Fin (r+2)) :
    z.span i * (n:ℝ) * z.odds i = weight x i.succ := by
  have h := z.n_pos
  have hw := weight_pos x i.succ
  rw [span,odds,add_mul,div_mul_cancel₀ _ h.ne',one_mul,add_comm]
  exact mul_div_cancel₀ _ (by positivity)

theorem second_length (h : z.Regular A) (i : Fin (r+3)) :
    z.secondMoment i ≤ secondConstant r A * weight x i * z.length i := by
  have hw := weight_pos x i
  have ht := z.length_pos i
  cases i using Fin.cases with
  | zero =>
    have htop := z.top_weight
    have hl : (d:ℝ) ≤ (r+3:ℝ)*z.length 0 := by
      rw [length,mul_add,mul_one,← mul_div_assoc]
      linarith only [(le_div_iff₀ z.n_pos).mpr htop,Nat.cast_nonneg (α:=ℝ) r]
    have hs := mul_le_mul hl htop (by positivity) (by positivity)
    have hc : ((r+3:ℝ)^2) ≤ secondConstant r A := le_max_left _ _
    linarith only [z.second_upper 0,hs,mul_le_mul_of_nonneg_right hc (mul_nonneg hw.le ht.le)]
  | succ i =>
    refine (z.second_marginal h i).trans ?_
    have hc : powerBound r 2 A ≤ secondConstant r A := le_max_right _ _
    calc
      _ = powerBound r 2 A * weight x i.succ * z.span i := by rw [← z.span_odds i]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hw.le) ht.le

def crossMoment (i j : Fin (r+3)) :=
  ∑ α : Atom r d, (α.val i:ℝ)*α.val j*exp (affineColorLog α z.u z.v)

theorem length_compare (hij : i < j) : z.length i * weight x j ≤ z.length j * weight x i := by
  unfold length
  rw [add_mul,add_mul,one_mul,one_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (weight x i)]
  exact add_le_add (weight_sorted x hij.le) le_rfl

theorem cross_bound (h : z.Regular A) (hij : i < j) :
    z.crossMoment i j ≤ secondConstant r A * weight x i * z.length j := by
  have hu : 2*z.length i*z.length j*z.crossMoment i j ≤
      z.length j ^ 2 * z.secondMoment i + z.length i ^ 2 * z.secondMoment j := by
    unfold crossMoment secondMoment
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro α _
    linarith only [mul_nonneg (sq_nonneg (z.length j * α.val i - z.length i * α.val j))
      (exp_pos (affineColorLog α z.u z.v)).le]
  have hi := z.length_pos i
  have hj := z.length_pos j
  have hc := secondConstant_pos (r:=r) (A:=A)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*z.length i*z.length j)
  linarith only [hu,mul_le_mul_of_nonneg_left (z.second_length h i) (sq_nonneg (z.length j)),
    mul_le_mul_of_nonneg_left (z.second_length h j) (sq_nonneg (z.length i)),
    mul_le_mul_of_nonneg_left (z.length_compare hij)
      (by positivity : 0 ≤ secondConstant r A * z.length i * z.length j)]

theorem edge_point_upper (h : z.Regular A) (hij : i < j) (α : Atom r d) :
    z.edgeTerm i j α ≤ curvatureBound A * (occ i j α*exp (affineColorLog α z.u z.v)) := by
  have he := sub_pos.mpr (exp_lt_one_iff.mpr (z.eqs.2.1 α))
  have hc : binaryDensity (affineColorLog α z.u z.v) /
      (1-exp (affineColorLog α z.u z.v)*z.quotientRadius i j) ≤
      binaryCurvature (affineColorLog α z.u z.v) := by
    rw [binaryCurvature,sq,← div_div]
    exact div_le_div_of_nonneg_left (Color.density_nonneg (z.eqs.2.1 _)) he
      (sub_le_sub_left (mul_le_of_le_one_right (exp_pos _).le (z.quotient_le hij)) _)
  refine (mul_le_mul_of_nonneg_left (hc.trans (z.curvature_upper h α)) (occ_nonneg _)).trans_eq ?_
  ring

def edgeConstant (r : ℕ) (A : ℝ) := curvatureBound A*(secondConstant r A + 1)

theorem edge_upper (h : z.Regular A) (hij : i < j) :
    z.edgeSum i j ≤ edgeConstant r A * weight x i * z.length j := by
  have ht := sum_le_sum (s:=univ) fun α _ => z.edge_point_upper h hij α
  rw [← mul_sum] at ht
  have hu : ∑ α : Atom r d, (α.val i:ℝ)*exp (affineColorLog α z.u z.v) ≤ weight x i := by
    rw [← z.eqs.2.2 i]
    apply sum_le_sum
    intro α _
    exact mul_le_mul_of_nonneg_left (le_div_self (exp_pos _).le
      (sub_pos.mpr (exp_lt_one_iff.mpr (z.eqs.2.1 _))) (sub_le_self _ (exp_pos _).le))
      (Nat.cast_nonneg _)
  have hs : ∑ α : Atom r d, occ i j α*exp (affineColorLog α z.u z.v) ≤
      (secondConstant r A+1)*weight x i*z.length j := by
    simp only [occ,mul_add,mul_one,add_mul,sum_add_distrib]
    have hb := z.cross_bound h hij
    unfold crossMoment at hb
    linarith only [hb,hu,le_mul_of_one_le_right (weight_pos x i).le (z.length_ge j)]
  refine (ht.trans (mul_le_mul_of_nonneg_left hs (curvatureBound_pos h.one).le)).trans_eq ?_
  unfold edgeConstant; ring

end
end Foulkes.FixedScale.LargeBox.Saddle
