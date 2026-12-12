import Foulkes.FixedScale.LargeBox.Deficit

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Foulkes.Finite Real
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d)
  (ψ : ℝ) (φ : Fin (r+3) → ℝ)

theorem image_loss {f : z.Index → Atom r d} (hf : Function.Injective f) :
    ∑ k, z.lossTerm ψ φ (f k) ≤ z.loss ψ φ := by
  rw [← sum_image hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun α _ _ => z.term_nonneg ψ φ α

def block := (Fintype.card z.Index:ℝ) * z.floorMass

theorem block_pos : 0 < z.block :=
  mul_pos (Nat.cast_pos.mpr Fintype.card_pos) z.floorMass_pos

/-- Shift the whole packed box along a single coordinate. Comparing the
two phases eliminates every other coordinate, including the count phase. -/
theorem lag (hφ : φ 0 = 0) (i : Fin (r+2)) {j : ℕ} (hj : j < z.width i) :
    z.block * z.odds i * (1-cos (j*φ i.succ)) ≤ 4*z.loss ψ φ := by
  have ht (k : z.Index) :
      z.floorMass * z.odds i * (1-cos (j*φ i.succ)) ≤
        2 * (z.lossTerm ψ φ (z.shifted i hj k) + z.lossTerm ψ φ (z.pack k)) := by
    have h := one_sub_cos_sub_le (affineColorLog (z.shifted i hj k) ψ φ)
      (affineColorLog (z.pack k) ψ φ)
    rw [show affineColorLog (z.shifted i hj k) ψ φ - affineColorLog (z.pack k) ψ φ =
        j*φ i.succ by rw [z.shifted_log _ _ _ ψ φ hφ,add_sub_cancel_left]] at h
    refine (mul_le_mul_of_nonneg_left h (mul_nonneg z.floorMass_pos.le (z.odds_pos _).le)).trans ?_
    rw [mul_left_comm,mul_add]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (z.shifted_floor i hj k) (sub_nonneg.mpr (cos_le_one _)))
      (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right z.floorMass_pos.le
        (z.odds_le_one _)).trans (z.pack_floor k)) (sub_nonneg.mpr (cos_le_one _)))) (by norm_num)
  have hs := sum_le_sum (s:=univ) fun k _ => ht k
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_add_distrib,← mul_assoc,← mul_assoc] at hs
  refine hs.trans ?_
  linarith only [z.image_loss ψ φ z.pack_injective,z.image_loss ψ φ (z.shifted_injective i hj)]

theorem spatial (hφ : φ 0 = 0) (i : Fin (r+2)) (hi : |φ i.succ| ≤ π) :
    z.block * z.odds i * min 1 ((z.width i:ℝ)*|φ i.succ|)^2 ≤ 144*π^2*z.loss ψ φ := by
  have hw : 2 ≤ z.width i := le_max_left _ _
  have hp : 0 < (z.width i:ℝ) := by exact_mod_cast (show 0 < z.width i by omega)
  have hc := binary_cosine_deficit_block hw hi 0
  simp only [zero_add] at hc
  have h := sum_le_sum (s:=range (z.width i)) fun j hj => z.lag ψ φ hφ i (mem_range.mp hj)
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at h
  have h' := (mul_le_mul_of_nonneg_left hc (mul_nonneg z.block_pos.le (z.odds_pos i).le)).trans h
  apply le_of_mul_le_mul_left _ hp
  have h'' := mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ) ≤ 36*π^2)
  convert h'' using 1
  · field_simp
  · ring

theorem index_lag (hφ : φ 0 = 0) (k : z.Index) (i : Fin (r+2)) :
    z.block * (1-cos ((k i).val*φ i.succ)) ≤ 8*z.loss ψ φ := by
  by_cases hi : (k i).val = 0
  · simpa [hi] using mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (z.loss_nonneg ψ φ)
  have h₁ : (1:ℝ) ≤ (k i).val := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
  have hn := z.n_pos
  have h₂ := (le_div_iff₀ (by positivity)).mp (h₁.trans (z.index_bound k i))
  have ho : 1/2 ≤ z.odds i :=
    (le_div_iff₀ (add_pos (weight_pos _ _) hn)).mpr (by linarith)
  have h := z.lag ψ φ hφ i (lt_of_lt_of_le (k i).isLt (le_max_right _ _))
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ho z.block_pos.le)
    (sub_nonneg.mpr (cos_le_one ((k i).val*φ i.succ)))
  linarith only [h,hs]

theorem index_sum (hφ : φ 0 = 0) (k : z.Index) (s : Finset (Fin (r+2))) :
    z.block * (1-cos (∑ i ∈ s, (k i).val*φ i.succ)) ≤ 4^s.card*(8*z.loss ψ φ) := by
  have hp := z.loss_nonneg ψ φ
  induction s using Finset.induction_on with
  | empty => simp; positivity
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,pow_succ]
    have hc := one_sub_cos_sub_le ((k i).val*φ i.succ) (-(∑ j ∈ s, (k j).val*φ j.succ))
    rw [sub_neg_eq_add,cos_neg] at hc
    have h := mul_le_mul_of_nonneg_left hc z.block_pos.le
    have hu := le_mul_of_one_le_left (by positivity : 0 ≤ 8*z.loss ψ φ)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=s.card))
    linarith only [z.index_lag ψ φ hφ k i,ih,h,hu]

theorem count_deficit (hφ : φ 0 = 0) :
    z.block * (1-cos ψ) ≤ (2+16*4^(r+2))*z.loss ψ φ := by
  have ht (k : z.Index) :
      z.floorMass * (z.block * (1-cos ψ)) ≤
        2*(z.block*z.lossTerm ψ φ (z.pack k) + z.floorMass*(4^(r+2)*(8*z.loss ψ φ))) := by
    have hc := one_sub_cos_sub_le (affineColorLog (z.pack k) ψ φ)
      (∑ i, (k i).val*φ i.succ)
    rw [show affineColorLog (z.pack k) ψ φ - (∑ i, (k i).val*φ i.succ) = ψ by
      simp [affineColorLog, Fin.sum_univ_succ, hφ]] at hc
    have hs := z.index_sum ψ φ hφ k univ
    rw [card_univ,Fintype.card_fin] at hs
    have hm := mul_le_mul_of_nonneg_right (z.pack_floor k)
      (sub_nonneg.mpr (cos_le_one (affineColorLog (z.pack k) ψ φ)))
    unfold lossTerm
    linarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg z.floorMass_pos.le z.block_pos.le),
      mul_le_mul_of_nonneg_left hm z.block_pos.le, mul_le_mul_of_nonneg_left hs z.floorMass_pos.le]
  have h := sum_le_sum (s:=univ) fun k _ => ht k
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_add_distrib,← mul_sum,sum_const,
    card_univ,nsmul_eq_mul,← mul_assoc,← mul_assoc (Fintype.card z.Index:ℝ) z.floorMass] at h
  apply le_of_mul_le_mul_left _ z.block_pos
  refine h.trans ?_
  change 2*(z.block*_ + z.block*_) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (z.image_loss ψ φ z.pack_injective) z.block_pos.le]

theorem count_phase (hφ : φ 0 = 0) (hψ : |ψ| ≤ π) :
    z.block * ψ^2 ≤ π^2*(1+8*4^(r+2))*z.loss ψ φ := by
  have h := Real.cos_le_one_sub_mul_cos_sq hψ
  have hs : 2/π^2 * ψ^2 ≤ 1-cos ψ := by linarith
  have hu := (mul_le_mul_of_nonneg_left hs z.block_pos.le).trans (z.count_deficit ψ φ hφ)
  have hh := mul_le_mul_of_nonneg_left hu (by positivity : (0:ℝ) ≤ π^2)
  field_simp at hh
  linarith

def phaseSize := ψ^2 + ∑ i, z.odds i * min 1 ((z.width i:ℝ)*|φ i.succ|)^2

def phaseBound (r : ℕ) : ℝ := π^2*(1+8*4^(r+2)) + (r+2:ℝ)*(144*π^2)

theorem phase_loss (hφ : φ 0 = 0) (hs : ∀ i, |φ i| ≤ π) (hψ : |ψ| ≤ π) :
    z.block * z.phaseSize ψ φ ≤ phaseBound r * z.loss ψ φ := by
  rw [phaseSize,phaseBound,mul_add,add_mul, mul_sum]
  apply add_le_add (z.count_phase ψ φ hφ hψ)
  simp_rw [← mul_assoc]
  have h := sum_le_sum (s:=univ) fun i _ => z.spatial ψ φ hφ i (hs _)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,Nat.cast_add,Nat.cast_ofNat] at h
  simpa only [mul_assoc] using h

def decay (r : ℕ) (C : ℝ) := exp (-bound r) / (1+4*C)^(r+2) / phaseBound r / 4

theorem decay_pos {C : ℝ} (hC : 1 ≤ C) : 0 < decay r C := by
  have := zero_lt_one.trans_le hC
  unfold decay phaseBound
  positivity

local instance : Fact (0 < (2 : ℝ) * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

/-- Fourier localization at the discrete saddle. The same positive constant
works for both rectangles and depends only on rank and degree ratio. -/
theorem localization {C : ℝ} (hC : 1 ≤ C) (ha : r+3 ≤ x.a)
    (hn : (n:ℝ) ≤ C*x.a) (hw : 2 ≤ x.volumeRatio)
    (hφ : φ 0 = 0) (hs : ∀ i, |φ i| ≤ π) (hψ : |ψ| ≤ π) :
    (∏ α : Atom r d, (1-exp (affineColorLog α z.u z.v))) *
      ‖angularEuler (fun α : Atom r d => (z.radius.t : ℂ) * complexInnerWeight
        (angularPoint (fun i => (z.radius.y i : ℂ)) (fun i => (φ i : Angle))) α)
          (ψ : Angle)‖ ≤ exp (-decay r C * x.a * z.phaseSize ψ φ) := by
  refine (z.angular_bound ψ φ).trans (exp_le_exp.mpr ?_)
  have hp : 0 ≤ z.phaseSize ψ φ := add_nonneg (sq_nonneg _) (sum_nonneg
    fun i _ => mul_nonneg (z.odds_pos _).le (sq_nonneg _))
  have hq : 0 < phaseBound r := by unfold phaseBound; positivity
  have h := (mul_le_mul_of_nonneg_right (z.floor_weight hC ha hn hw) hp).trans
    (z.phase_loss ψ φ hφ hs hψ)
  have ht := (div_le_iff₀ hq).mpr (h.trans_eq (mul_comm _ _))
  unfold decay
  rw [neg_mul,neg_mul,neg_div,neg_le_neg_iff]
  convert div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 4) using 1
  ring

end
end Foulkes.FixedScale.LargeBox.Saddle
