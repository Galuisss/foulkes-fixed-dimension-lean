import Foulkes.Transition.ReferenceSecant
import Foulkes.Transition.Box.Hessian
import Foulkes.FixedScale.Spatial.Sizes

namespace Foulkes.FixedScale.Transition

open Finset Real Spatial
open scoped BigOperators
noncomputable section

/-- The lower edge of the fixed width-normalized reference chart. -/
def lowerReferenceLog {k : ℕ} (w : Fin k → ℝ) (i : Fin k) : ℝ := w i-slack w i/2

/-- The grid lower bound at the lower edge of the normalized chart. -/
def referenceSecantLower (r : ℕ) : ℝ :=
  exp (2*(2*log (exp (-1))-3*((r:ℝ)+2)*(1+2)))/(8*2^(r+2)*Box.Rectangle.phaseBound r)

theorem referenceSecantLower_pos (r : ℕ) : 0 < referenceSecantLower r :=
  div_pos (exp_pos _) (mul_pos (by positivity) Box.Rectangle.phaseBound_pos)

/-- A symmetric secant matrix on the reference chart is coercive in
its diagonally normalized coordinates, including rows of bounded load. -/
theorem referenceSecant_quadratic_lower {r d : ℕ} {W : Fin (r+2) → ℝ}
    (z : Spatial.Saddle d W 0) (hW : 2^(r+3) < W 0)
    (C : Spatial.Atom (r+2) d → ℝ)
    (hC : ∀ α ∈ parts (r+2) d 2,
      binaryCurvature (logAt α 0 (lowerReferenceLog z.v)) ≤ C α)
    (v : Fin (r+2) → ℝ) :
    referenceSecantLower r*(∑ i, z.mass i*(v i)^2) ≤
      ∑ α ∈ parts (r+2) d 2, C α*(∑ i, coordinate z.v α i*v i)^2 := by
  let y := lowerReferenceLog z.v
  let φ := Spatial.Saddle.pad (fun i => slack z.v i*v i)
  let B := z.box
  let E := z.sparsity
  have hv (i : Fin (r+2)) : y i < 0 :=
    (sub_le_self _ (div_nonneg (slack_pos z.neg i).le (by norm_num))).trans_lt (z.neg i)
  have hR := z.radii hW (M:=0) (by norm_num)
  have hR' : B.Radii 0 (Spatial.Saddle.pad y) E 0 3 (exp (-1)) := by
    refine ⟨rfl,by norm_num,by norm_num,hR.anchor_pos,hR.anchor_le,hR.odds_pos,hR.odds_le,hR.long,?_⟩
    intro i
    have hStep : (0:ℝ) < B.width i := by exact_mod_cast B.width_pos i
    have hslack : slack z.v i*(B.width i:ℝ) ≤ 1 := by
      have hs := mul_le_mul_of_nonneg_left (steps_le z.neg i) (slack_pos z.neg i).le
      exact hs.trans_eq (mul_inv_cancel₀ (slack_pos z.neg i).ne')
    have hh : slack z.v i/2 ≤ 1/(B.width i:ℝ) := by
      rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 2) hStep]
      linarith only [hslack]
    have he := hR.spatial i
    change log (E i)-2/(B.width i:ℝ) ≤ z.v i at he
    change log (E i)-3/(B.width i:ℝ) ≤ z.v i-slack z.v i/2
    linarith only [he,hh,show (3:ℝ)/B.width i = 2/B.width i+1/B.width i by ring]
  have hPole (α : Spatial.Atom (r+2) d) (hα : α ∈ parts (r+2) d 2) :
      Box.atomRadius 0 (Spatial.Saddle.pad y) α < 1 := by
    rw [Box.atomRadius,Box.Rectangle.affine_of_succ _ _ _ rfl]
    exact exp_lt_one_iff.mpr (logAt_neg le_rfl hv (nonsingleton _ _ α hα))
  let V : ℝ := ∏ i, (B.width i:ℝ)
  have hQ := B.count_spatial_hessian_lower (S:=parts (r+2) d 2) (R:=V) (K:=1)
    (covers z.neg z.fits) hR' (by norm_num) (by simp [V]) hPole (φ:=φ) (ψ:=0) rfl
  let q := ∑ α ∈ parts (r+2) d 2, C α*(∑ i, coordinate z.v α i*v i)^2
  have hQ' : Box.pressureQuadratic (parts (r+2) d 2) 0 (Spatial.Saddle.pad y) 0 φ ≤ q := by
    unfold Box.pressureQuadratic q
    apply sum_le_sum
    intro α hα
    simp only [Box.Rectangle.affine_of_succ _ _ _ (rfl : Spatial.Saddle.pad y 0 = 0),
      Box.Rectangle.affine_of_succ _ _ _ (rfl : φ 0 = 0),zero_add,φ,coordinate,mul_assoc]
    have hc := hC α hα
    simp only [logAt,zero_add,part,Spatial.Saddle.pad,Fin.cons_succ,y] at hc ⊢
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hMass (i : Fin (r+2)) : z.mass i ≤ 2*E i*volume z.v := by
    have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (z.radius_le i) (by norm_num : (0:ℝ) ≤ 2))
      z.volume_pos.le
    exact (z.mass_le i).trans (by simpa only [amount,mul_assoc] using hp)
  have hSteps (i : Fin (r+2)) : 1/2 ≤ (B.width i:ℝ)*slack z.v i := by
    have hh := mul_le_mul_of_nonneg_right (le_steps z.neg i) (slack_pos z.neg i).le
    have he : width z.v i*slack z.v i = 1 := inv_mul_cancel₀ (slack_pos z.neg i).ne'
    rw [he,mul_assoc] at hh
    exact (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mpr hh
  have hD : (∑ i, z.mass i*(v i)^2) ≤ 8*volume z.v*B.diagonal E 0 φ := by
    simp only [Box.Rectangle.diagonal,zero_pow (by decide : 2 ≠ 0),zero_add,mul_sum,φ,Spatial.Saddle.pad,Fin.cons_succ]
    apply sum_le_sum
    intro i _
    rw [← mul_assoc (B.width i:ℝ),mul_pow]
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (hSteps i) 2
    have hs := mul_le_mul_of_nonneg_right he (show 0 ≤ E i*(v i)^2 from mul_nonneg (z.sparsity_pos i).le (sq_nonneg _))
    have hm := mul_le_mul_of_nonneg_right (hMass i) (sq_nonneg (v i))
    nlinarith only [hm,mul_le_mul_of_nonneg_left hs (show 0 ≤ 8*volume z.v from mul_nonneg (by norm_num) z.volume_pos.le)]
  have hV : volume z.v ≤ 2^(r+2)*V := by
    have he := filled_size z.neg z.fits
    change volume z.v ≤ 2^(r+2)*(Fintype.card B.Grid:ℝ) at he
    rwa [B.card_grid,Nat.cast_prod] at he
  have hdiag : 0 ≤ B.diagonal E 0 φ := by
    unfold Box.Rectangle.diagonal
    exact add_nonneg (sq_nonneg _) (sum_nonneg fun i _ => mul_nonneg (z.sparsity_pos i).le (sq_nonneg _))
  have hFin := hD.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV (by norm_num : (0:ℝ) ≤ 8)) hdiag)
  have hFloor : B.floorMass 0 3 (exp (-1)) = exp (2*(2*log (exp (-1))-3*((r:ℝ)+2)*(1+2))) := by
    simp [B,Spatial.Saddle.box,filled,Box.Rectangle.floorMass,Box.Rectangle.baseExponent]
    ring
  rw [referenceSecantLower,← hFloor,div_mul_eq_mul_div,div_le_iff₀ (mul_pos (by positivity) Box.Rectangle.phaseBound_pos)]
  rw [div_one] at hQ
  have hf := mul_le_mul_of_nonneg_left hFin (B.floorMass_pos 0 3 (exp (-1))).le
  have hq := hQ.trans (mul_le_mul_of_nonneg_left hQ' Box.Rectangle.phaseBound_pos.le)
  linarith only [hf,mul_le_mul_of_nonneg_left hq (show 0 ≤ 8*(2:ℝ)^(r+2) by positivity)]

end
end Foulkes.FixedScale.Transition
