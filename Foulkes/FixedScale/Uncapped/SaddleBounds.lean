import Foulkes.FixedScale.Uncapped.ScaleBounds
import Foulkes.FixedScale.Uncapped.Overhead

open scoped BigOperators
open Finset Real Foulkes.Finite

namespace Foulkes.FixedScale.Uncapped

open Parts

noncomputable section

/-- The selected extra-term saddle has the original configuration's
volume scale and head width, up to rank-dependent constants. -/
theorem extra_saddle_geometry (r : ℕ) :
    ∃ Cvol Chead : ℝ, 0 < Cvol ∧ 0 < Chead ∧
      ∀ (x : Configuration r) (j : ℕ) (η : Fin (r+1) → ℕ),
      Horizontal (fun i ↦ x.rows i.succ.succ) η 2 →
      1 ≤ x.m → x.m ≤ 8*extraLoads x j η 0 → (2 : ℝ)^(r+3) < extraLoads x j η 0 →
      ∀ z : Spatial.Saddle x.tailSize (extraLoads x j η) 0,
      Spatial.volume z.v ≤ Cvol*x.scale ∧
        Spatial.width z.v 0 ≤ 1+Chead*x.m/x.scale ∧
        -1 ≤ z.v 0 ∧
        (∀ i, Spatial.width z.v i ≤ (x.tailSize+1 : ℕ)) ∧
        (∀ i, -z.v i ≤ (r+3 : ℕ)*cutoffLog x) := by
  let Cvol := Spatial.Saddle.volumeConstant r 0*((r+4 : ℕ) : ℝ)^(r+2)
  let Chead := Spatial.Saddle.lowerConstant r 0*(8 : ℝ)^(r+2)*2^(r+2)*3
  have hL := Spatial.Saddle.lowerConstant_pos r 0
  have hCv : 0 < Cvol := by unfold Cvol Spatial.Saddle.volumeConstant; positivity
  have hCh : 0 < Chead := by unfold Chead; positivity
  refine ⟨Cvol,Chead,hCv,hCh,?_⟩
  intro x j η hη hm hm8 hbig z
  obtain ⟨R,hR⟩ := Spatial.scale_exists (fun i ↦ zero_le_one.trans (extraLoads_pos x j η i))
  have hs := extraScale_comparable x j hη (by norm_num : (2 : ℝ) ≤ 8) hm8 hR
  have hV := z.volume_le hR hbig (show -(0 : ℝ) ≤ 0 by norm_num)
  have hA := z.lower hbig (show -(0 : ℝ) ≤ 0 by norm_num) 0
  have hR₁ := z.scale_le hR
  have hV₀ := z.volume_pos
  have hw₀ : extraLoads x j η 0 ≤ 3*x.m := by
    have hh := extraLoads_head_le x j η
    linarith only [hh,hm]
  have hWidth : Spatial.width z.v 0-1 ≤ Chead*x.m/x.scale := by
    have hScale : x.scale ≤ ((8 : ℝ)^(r+2)*2^(r+2))*Spatial.volume z.v := by
      refine hs.2.trans ?_
      nlinarith only [mul_le_mul_of_nonneg_left hR₁ (show 0 ≤ (8 : ℝ)^(r+2) by positivity)]
    have hWp : 0 ≤ Spatial.width z.v 0-1 := sub_nonneg.mpr (Spatial.width_ge z.neg 0)
    apply (le_div_iff₀ x.scale_pos).2
    calc
      _ ≤ (Spatial.width z.v 0-1)*(((8 : ℝ)^(r+2)*2^(r+2))*Spatial.volume z.v) :=
        mul_le_mul_of_nonneg_left hScale hWp
      _ = ((8 : ℝ)^(r+2)*2^(r+2))*((Spatial.width z.v 0-1)*Spatial.volume z.v) := by ring
      _ ≤ ((8 : ℝ)^(r+2)*2^(r+2))*(Spatial.Saddle.lowerConstant r 0*(3*x.m)) :=
        mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_left hw₀ hL.le)) (by positivity)
      _ = _ := by unfold Chead; ring
  have hV' : Spatial.volume z.v ≤ Cvol*x.scale := hV.trans
    ((mul_le_mul_of_nonneg_left hs.1 (show 0 ≤ Spatial.Saddle.volumeConstant r 0 by
      unfold Spatial.Saddle.volumeConstant; positivity)).trans_eq (by unfold Cvol; ring))
  refine ⟨hV',by linarith only [hWidth],z.large_head hbig,
    (fun i ↦ by simpa only [Nat.cast_add,Nat.cast_one] using z.width_le i),?_⟩
  intro i
  let B : ℝ := (x.tailSize+1 : ℕ)
  have hB : 1 ≤ B := by unfold B; exact_mod_cast Nat.succ_pos x.tailSize
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have h := (z.mem_box (extraLoads_pos x j η)).1 i
  change log (1/(2*((x.tailSize : ℝ)+1)*((x.tailSize : ℝ)+1)^(r+2))) ≤ z.v i at h
  have hB' : (x.tailSize : ℝ)+1 = B := by simp [B]
  rw [hB',one_div,log_inv,log_mul (by positivity : (2*B) ≠ 0) (pow_pos hB₀ _).ne',log_pow] at h
  have hL : log B ≤ cutoffLog x := log_le_log hB₀ (show B ≤ 8*B by linarith only [hB])
  have hL' : log (2*B) ≤ cutoffLog x := log_le_log (by positivity) (show 2*B ≤ 8*B by linarith only [hB])
  have hh := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ (r+2 : ℕ) by positivity)
  push_cast at h hh ⊢
  linarith only [h,hh,hL']

/-- The ratio between a tail width and the head width forces the
separation needed to shift an entire tail part by the head letter. -/
theorem extra_saddle_tail_separation {r : ℕ} {x : Configuration r} {j : ℕ} {η : Fin (r+1) → ℕ}
    (z : Spatial.Saddle x.tailSize (extraLoads x j η) 0) (hbig : (2 : ℝ)^(r+3) < extraLoads x j η 0)
    (i : Fin (r+1))
    (hsmall : 8*(Spatial.volume z.v+Spatial.Saddle.lowerConstant r 0*extraLoads x j η i.succ) <
      extraLoads x j η 0) :
    z.v i.succ ≤ 2*z.v 0 := by
  let A := Spatial.width z.v 0
  let W := Spatial.width z.v i.succ
  let V := Spatial.volume z.v
  let α := -z.v 0
  let h := extraLoads x j η 0
  let w := extraLoads x j η i.succ
  have hV := z.volume_pos
  have hα : 0 ≤ α := neg_nonneg.mpr (z.neg 0).le
  have hα₁ : α ≤ 1 := by have h := z.large_head hbig; unfold α; linarith only [h]
  have hA : 0 ≤ A := zero_le_one.trans (Spatial.width_ge z.neg 0)
  have hW : 0 < W := zero_lt_one.trans_le (Spatial.width_ge z.neg i.succ)
  have hHead : h ≤ 2*(A-1)*V := z.upper 0
  have hTail : (W-1)*V ≤ Spatial.Saddle.lowerConstant r 0*w :=
    z.lower hbig (show -(0 : ℝ) ≤ 0 by norm_num) i.succ
  have hsmall' : 8*(V+Spatial.Saddle.lowerConstant r 0*w) < h := hsmall
  have hWA : 4*W < A := by
    by_contra! hn
    nlinarith only [hHead,hTail,hsmall',hV,mul_le_mul_of_nonneg_right hn hV.le]
  have hScale : α*A ≤ 2 := by
    have he := Spatial.width_upper z.neg 0
    change α*(A-1) ≤ 1 at he
    nlinarith only [he,hα₁]
  by_contra! hn
  have hneg : -(z.v i.succ) < 2*α := by unfold α; linarith only [hn]
  have hw := Spatial.width_lower z.neg i.succ
  change 1 ≤ -(z.v i.succ)*W at hw
  have hr := mul_lt_mul_of_pos_right hneg hW
  have hs := mul_le_mul_of_nonneg_left hWA.le hα
  nlinarith only [hw,hr,hs,hScale]

end
end Foulkes.FixedScale.Uncapped
