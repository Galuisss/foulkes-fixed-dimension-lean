import Foulkes.FixedScale.Spatial.Symmetry

namespace Foulkes.FixedScale.Spatial
open Finset Real
noncomputable section
variable {r d : ℕ} {u M : ℝ} {v w : Fin (r+2) → ℝ}

def buffer (r : ℕ) : ℝ := 8*((r:ℝ)+3)
def ceiling (r d : ℕ) : ℝ := -(buffer r/(d:ℝ))
theorem buffer_pos (r : ℕ) : 0 < buffer r := by unfold buffer;positivity

theorem cap_fits (hd : 2*buffer r ≤ (d:ℝ)) (hv : v ∈ Domain (r+2) (ceiling r d)) :
    Fits v d := by
  have hb := buffer_pos r
  have hd' : (0:ℝ) < d := by linarith
  have hc : ceiling r d < 0 := neg_neg_of_pos (div_pos hb hd')
  have hh (i) : v i < 0 := (hv i).trans_lt hc
  have hu (i) : (steps v i:ℝ) ≤ 1+d/buffer r := by
    refine (steps_le hh i).trans ?_
    have he := mul_le_mul_of_nonneg_right (neg_le_neg (hv i)) (sub_nonneg.mpr (width_ge hh i))
    rw [ceiling,neg_neg,div_mul_eq_mul_div] at he
    have hl := (div_le_iff₀ hd').mp (he.trans (width_upper hh i))
    rw [add_comm (1:ℝ),← sub_le_iff_le_add,le_div_iff₀ hb]
    linarith only [hl]
  have ht := sum_le_sum (s:=univ) fun i _ => hu i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat] at ht
  suffices 2*(2+∑ i, (steps v i:ℝ)) ≤ d by exact_mod_cast this
  have hk : ((r:ℝ)+2)*(d/buffer r) ≤ (d:ℝ)/8 := by
    rw [← mul_div_assoc,div_le_div_iff₀ hb (by norm_num)]
    unfold buffer; linarith
  unfold buffer at hd
  linarith only [ht,hk,hd,Nat.cast_nonneg (α:=ℝ) r]

def endpointConstant (r : ℕ) (M : ℝ) :=
  exp (-M-2-((r:ℝ)+3))/(2 * (buffer r)^2 * 2^(r+3))

theorem endpoint_pos (r : ℕ) (M : ℝ) : 0 < endpointConstant r M := by
  have := buffer_pos r
  unfold endpointConstant;positivity

theorem endpoint_load (hd : 2*buffer r ≤ (d:ℝ)) (hu : u ≤ 0) (hM : -M ≤ u)
    (hv : v ∈ Domain (r+2) (ceiling r d)) (h₀ : v 0 = ceiling r d) :
    endpointConstant r M*d^2 ≤ load (parts (r+2) d 2) u v 0 := by
  have hb := buffer_pos r
  have hd' : (0:ℝ) < d := by linarith
  have hc : ceiling r d < 0 := neg_neg_of_pos (div_pos hb hd')
  have hh (i) : v i < 0 := (hv i).trans_lt hc
  have H := width_lower hh 0
  rw [h₀,ceiling,neg_neg,div_mul_eq_mul_div,le_div_iff₀ hd'] at H
  have ht : width v 0 ≤ volume v := by
    rw [volume,← mul_prod_erase _ _ (mem_univ 0)]
    exact le_mul_of_one_le_right (zero_le_one.trans (width_ge hh 0)) (one_le_prod₀ fun j _ => width_ge hh j)
  have hl : (d:ℝ) ≤ buffer r*volume v :=
    (by linarith only [H] : (d:ℝ) ≤ buffer r*width v 0).trans (mul_le_mul_of_nonneg_left ht hb.le)
  have hr : (d:ℝ) ≤ 2*buffer r*(width v 0-1) := by linarith
  have hw : -1 ≤ v 0 := by rw [h₀,ceiling,neg_le_neg_iff,div_le_one hd'];linarith
  have hs := exp_le_exp.mpr (show -M-2-((r:ℝ)+3) ≤ u+2*v 0-((r:ℝ)+3) by linarith)
  have hp := mul_le_mul_of_nonneg_right hs (mul_nonneg (sub_nonneg.mpr (width_ge hh 0))
    (zero_le_one.trans (volume_ge hh)))
  have he := load_lower hh (cap_fits hd hv) hu 0
  rw [endpointConstant,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hm : exp (-M-2-((r:ℝ)+3)) * ((width v 0-1)*volume v) ≤
      2^(r+3)*load (parts (r+2) d 2) u v 0 := hp.trans (by rw [← mul_assoc];exact he)
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul hr hl hd'.le (hd'.le.trans hr))
    (exp_pos (-M-2-((r:ℝ)+3))).le,mul_le_mul_of_nonneg_left hm (sq_nonneg (buffer r))]

end
end Foulkes.FixedScale.Spatial
