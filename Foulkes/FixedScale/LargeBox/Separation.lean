import Foulkes.FixedScale.LargeBox.Marginal

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Foulkes.Finite Real
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A : ℝ}

theorem density_support {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    binaryDensity a - binaryDensity b ≤ binaryCurvature a * (a-b) := by
  have h₁ := sub_pos.mpr (exp_lt_one_iff.mpr ha)
  have h₂ := sub_pos.mpr (exp_lt_one_iff.mpr hb)
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le
  rw [← exp_add,add_sub_cancel] at he
  have hd : binaryDensity a - binaryDensity b ≤ (exp a-exp b)/(1-exp a)^2 := by
    unfold binaryDensity
    field_simp
    linarith only [sq_nonneg (exp a-exp b)]
  refine hd.trans ?_
  rw [binaryCurvature,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [he]) (sq_nonneg _)

def curvatureBound (A : ℝ) := ((1-exp (-A⁻¹))^2)⁻¹

theorem curvatureBound_pos (hA : 1 ≤ A) : 0 < curvatureBound A := by
  have h : 0 < A := zero_lt_one.trans_le hA
  exact inv_pos.mpr (pow_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr h)))) 2)

theorem affine_le (α : Atom r d) : affineColorLog α z.u z.v ≤ z.u :=
  add_le_of_nonpos_right (sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (z.v_nonpos i))

theorem curvature_upper (h : z.Regular A) (α : Atom r d) :
    binaryCurvature (affineColorLog α z.u z.v) ≤
      exp (affineColorLog α z.u z.v) * curvatureBound A := by
  have hp := zero_lt_one.trans_le h.one
  have he := sub_le_sub_left (exp_le_exp.mpr ((z.affine_le α).trans h.pole)) 1
  have hl := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr hp)))
  rw [binaryCurvature,curvatureBound,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (exp_pos _).le (sq_pos_of_pos hl) (pow_le_pow_left₀ hl.le he 2)

theorem swap_argument {i j : Fin (r+3)} (hij : i < j) (α : Atom r d) :
    affineColorLog α z.u z.v - affineColorLog (permute d (Equiv.swap i j) α) z.u z.v =
      ((α.val i:ℝ) - α.val j)*(z.v i-z.v j) := by
  have ht (l : Fin (r+3)) :
      (α.val l:ℝ)*z.v l - ((permute d (Equiv.swap i j) α).val l:ℝ)*z.v l =
        (if l=i then ((α.val i:ℝ)-α.val j)*z.v i else 0) +
        (if l=j then ((α.val j:ℝ)-α.val i)*z.v j else 0) := by
    by_cases h₁ : l=i
    · subst l; simp [permute,hij.ne]; ring
    by_cases h₂ : l=j
    · subst l; simp [permute,hij.ne.symm]; ring
    simp [permute,h₁,h₂,Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  unfold affineColorLog
  rw [add_sub_add_left_eq_sub,← sum_sub_distrib]
  simp_rw [ht,sum_add_distrib]
  simp; ring

def secondMoment (i : Fin (r+3)) :=
  ∑ α : Atom r d, (α.val i:ℝ)^2 * exp (affineColorLog α z.u z.v)

theorem load_gap (h : z.Regular A) {i j : Fin (r+3)} (hij : i < j) :
    weight x i - weight x j ≤ (z.v i-z.v j)*curvatureBound A*z.secondMoment i := by
  have he : weight x j = ∑ α : Atom r d, (α.val i:ℝ) *
      binaryDensity (affineColorLog (permute d (Equiv.swap i j) α) z.u z.v) := by
    rw [← z.eqs.2.2 j]
    symm
    apply Fintype.sum_equiv (permute d (Equiv.swap i j))
    intro α
    simp [permute]
  rw [he,← z.eqs.2.2 i,← sum_sub_distrib,secondMoment,mul_sum]
  apply sum_le_sum
  intro α _
  rw [← mul_sub]
  have h₁ := density_support (z.eqs.2.1 α) (z.eqs.2.1 (permute d (Equiv.swap i j) α))
  rw [z.swap_argument hij] at h₁
  have hgap := sub_nonneg.mpr (z.data.2.1 hij.le)
  have hκ : 0 ≤ binaryCurvature (affineColorLog α z.u z.v) := by unfold binaryCurvature; positivity
  have hs := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (sub_le_self (α.val i:ℝ) (Nat.cast_nonneg (α.val j))) hgap) hκ
  have hu := mul_le_mul_of_nonneg_right (z.curvature_upper h α)
    (mul_nonneg (Nat.cast_nonneg (α.val i)) hgap)
  refine (mul_le_mul_of_nonneg_left (h₁.trans (hs.trans hu)) (Nat.cast_nonneg _)).trans_eq ?_
  ring

theorem second_upper (i : Fin (r+3)) : z.secondMoment i ≤ (d:ℝ)^2*n := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left z.exp_count (sq_nonneg (d:ℝ)))
  rw [mul_sum]
  apply sum_le_sum
  intro α _
  have h : α.val i ≤ d :=
    (single_le_sum (f:=α.val) (fun _ _ => Nat.zero_le _) (mem_univ _)).trans_eq
      (mem_piAntidiag.mp α.property).1
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) 2)
    (exp_pos _).le

theorem second_marginal (h : z.Regular A) (i : Fin (r+2)) :
    z.secondMoment i.succ ≤ z.span i ^ 2 * (powerBound r 2 A * n * z.odds i) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (z.marginal h i (p:=2) (by decide))
    (sq_nonneg (z.span i)))
  rw [mul_sum]
  apply sum_le_sum
  intro α _
  rw [← mul_assoc,← mul_pow,normalized,mul_div_cancel₀ _ (z.span_pos i).ne']
  have := zero_lt_one.trans_le h.one
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (le_add_of_nonneg_right
    (div_nonneg (z.distance_nonneg α) (by positivity)))) (sq_nonneg _)

theorem v_strict (h : z.Regular A) : StrictAnti z.v := by
  intro i j hij
  apply (z.data.2.1 hij.le).lt_of_ne
  intro he
  have hu := z.load_gap h hij
  rw [he,sub_self,zero_mul,zero_mul] at hu
  exact (weight_strict x hij).not_ge (sub_nonpos.mp hu)

theorem gap_min (h : z.Regular A) (ha : r+3 ≤ x.a) {i j : Fin (r+3)} (hij : i < j) :
    1/2/(curvatureBound A*((d:ℝ)^2*n)) ≤ z.v i-z.v j := by
  have hp := curvatureBound_pos h.one
  have hn := z.n_pos
  have hd := z.d_pos
  rw [div_le_iff₀ (by positivity),← mul_assoc]
  have hm := z.load_gap h hij
  have he : (x.rows j:ℝ)+offset r j+1 ≤ (x.rows i:ℝ)+offset r i := by
    have h₁ : (x.rows j:ℝ) ≤ x.rows i := by exact_mod_cast x.sorted hij.le
    have h₂ : offset r j + 1 ≤ offset r i := by
      unfold offset
      exact_mod_cast (show weightStaircase (r+3) j + 1 + 1 ≤ weightStaircase (r+3) i + 1 from
        Nat.succ_le_succ (weightStaircase_strictAnti _ hij))
    linarith
  have hl : 1/2 ≤ weight x i - weight x j := by
    unfold weight
    linarith only [mul_le_mul_of_nonneg_right he (rescale_pos x).le,half_le_rescale x ha]
  exact (hl.trans hm).trans (mul_le_mul_of_nonneg_left (z.second_upper i)
    (mul_nonneg (sub_nonneg.mpr (z.data.2.1 hij.le)) hp.le))

end
end Foulkes.FixedScale.LargeBox.Saddle
