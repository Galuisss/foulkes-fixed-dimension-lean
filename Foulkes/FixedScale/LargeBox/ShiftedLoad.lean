import Foulkes.FixedScale.LargeBox.Localization

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Foulkes.Finite Real
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d)

/-- The load in one letter controls every translate of the packed box. -/
theorem shift_load (i : Fin (r+2)) {j : ℕ} (hj : 2*j ≤ d) :
    j * exp ((j:ℝ)*z.v i.succ) * z.block ≤ weight x i.succ := by
  let f (k : z.Index) :=
    ColorMove.move 0 i.succ (Ne.symm (Fin.succ_ne_zero i)) j (z.pack k) (z.half_room k hj)
  have hf : Function.Injective f := fun _ _ h => z.pack_injective (ColorMove.injective h)
  let g (α : Atom r d) := (α.val i.succ:ℝ)*binaryDensity (affineColorLog α z.u z.v)
  have hp (α : Atom r d) :
      exp (affineColorLog α z.u z.v) ≤ binaryDensity (affineColorLog α z.u z.v) :=
    le_div_self (exp_pos _).le (sub_pos.mpr (exp_lt_one_iff.mpr (z.eqs.2.1 α)))
      (sub_le_self _ (exp_pos _).le)
  have hterm (k : z.Index) : (j:ℝ)*exp (j*z.v i.succ)*z.floorMass ≤ g (f k) := by
    have hle : (j:ℝ) ≤ (f k).val i.succ := by
      exact_mod_cast (show j ≤ (f k).val i.succ by simp [f,ColorMove.move])
    have he : affineColorLog (f k) z.u z.v = affineColorLog (z.pack k) z.u z.v + j*z.v i.succ := by
      simp only [affineColorLog,f,ColorMove.sum_move,z.eqs.1,sub_zero,add_assoc]
    rw [mul_assoc]
    refine mul_le_mul hle (le_trans ?_ (hp _)) (mul_nonneg (exp_pos _).le z.floorMass_pos.le)
      (Nat.cast_nonneg _)
    rw [he,exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_right (z.pack_floor k) (exp_pos _).le
  have hsum := sum_le_sum (s:=univ) fun k _ => hterm k
  rw [sum_const,card_univ,nsmul_eq_mul,← sum_image hf.injOn,mul_left_comm] at hsum
  refine hsum.trans (le_trans ?_ (z.eqs.2.2 i.succ).le)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun α _ _ =>
    mul_nonneg (Nat.cast_nonneg _) ((exp_pos _).le.trans (hp α))

def span (_ : Saddle x n d) (i : Fin (r+2)) := 1+weight x i.succ/n

theorem span_ge (i : Fin (r+2)) : 1 ≤ z.span i :=
  le_add_of_nonneg_right (div_nonneg (weight_pos x _).le z.n_pos.le)

theorem span_pos (i : Fin (r+2)) : 0 < z.span i := zero_lt_one.trans_le (z.span_ge i)

theorem space_upper {A : ℝ} (hA : 1 ≤ A) (hn : (n:ℝ) ≤ A*z.block) (i : Fin (r+2)) :
    exp (z.v i.succ) ≤ 2*A*z.odds i := by
  have he := z.shift_load i (j:=1) (by have := x.a_ge_two; have := z.hd; omega)
  rw [Nat.cast_one,one_mul,one_mul] at he
  have hw := weight_pos x i.succ
  have hc := zero_lt_one.trans_le hA
  rw [odds,← mul_div_assoc,le_div_iff₀ (add_pos hw z.n_pos)]
  linarith only [mul_le_mul_of_nonneg_left hn (exp_pos (z.v i.succ)).le,
    mul_le_mul_of_nonneg_left he hc.le,
    mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (z.v_nonpos i.succ)) hw.le,
    mul_le_mul_of_nonneg_right hA hw.le]

/-- Choose a shift for which the exponential penalty is at most one half.
This controls the normalized length without separating the long and short rows. -/
theorem span_bound {A : ℝ} (hA : 1 ≤ A) (hn : (n:ℝ) ≤ A*z.block)
    (i : Fin (r+2)) {k : ℕ} (hk : k ≤ d) :
    (k:ℝ) / z.span i ≤ 4*A * (1 - k*z.v i.succ) := by
  let B := 1 - k*z.v i.succ
  have hb : 1 ≤ B := by
    unfold B
    linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) k) (z.v_nonpos i.succ)]
  have bp := zero_lt_one.trans_le hb
  let j := ⌊(k:ℝ)/(2*B)⌋₊
  have hj : j * (2*B) ≤ (k:ℝ) := (le_div_iff₀ (by positivity)).mp
    (Nat.floor_le (by positivity))
  have h2 : 2*j ≤ d := by
    have hl : (2:ℝ)*j ≤ k := by nlinarith [Nat.cast_nonneg (α:=ℝ) j]
    exact (show 2*j ≤ k by exact_mod_cast hl).trans hk
  have hsmall : -(1/2) ≤ (j:ℝ)*z.v i.succ := by
    apply le_of_mul_le_mul_right _ bp
    have hu := mul_le_mul_of_nonpos_right hj (z.v_nonpos i.succ)
    unfold B at *
    linarith only [hu]
  have he : 1/2 ≤ exp (j*z.v i.succ) := by linarith only [hsmall,add_one_le_exp (j*z.v i.succ)]
  have hj' : (j:ℝ)*n ≤ 2*A*weight x i.succ := by
    have hc := zero_lt_one.trans_le hA
    have h := z.shift_load i h2
    have hw : (j:ℝ)*z.block ≤ 2*weight x i.succ := by
      linarith only [h,mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg j)) z.block_pos.le]
    linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg j),mul_le_mul_of_nonneg_left hw hc.le]
  have hj₁ : (j:ℝ)+1 ≤ 2*A*z.span i := by
    have hs := (le_div_iff₀ z.n_pos).mpr hj'
    unfold span
    rw [mul_add,← mul_div_assoc]
    linarith only [hs,hA]
  have hl : (k:ℝ)/(2*B) < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have hm := (div_lt_iff₀ (by positivity)).mp (hl.trans_le hj₁)
  rw [div_le_iff₀ (z.span_pos i)]
  change (k:ℝ) ≤ 4*A*B*z.span i
  linarith only [hm]

end
end Foulkes.FixedScale.LargeBox.Saddle
