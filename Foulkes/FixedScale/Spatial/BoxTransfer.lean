import Foulkes.FixedScale.Spatial.Saddle
import Foulkes.Transition.Box.Fourier

namespace Foulkes.FixedScale.Spatial.Saddle
open Finset Real Transition
noncomputable section
variable {r d : ℕ} {w : Fin (r+2) → ℝ} {u M : ℝ} (z : Saddle d w u)

def pad (v : Fin (r+2) → ℝ) : Fin (r+3) → ℝ := Fin.cons 0 v

def box := filled z.neg z.fits

def sparsity (i : Fin (r+2)) := if 1 < steps z.v i then 1 else exp (z.v i)

theorem sparsity_pos (i) : 0 < z.sparsity i := by unfold sparsity;split_ifs <;> positivity

theorem sparsity_le (i) : z.sparsity i ≤ 1 := by
  unfold sparsity;split_ifs
  · exact le_rfl
  · exact exp_le_one_iff.mpr (z.neg i).le

theorem radius_le (i) : exp (z.v i) ≤ z.sparsity i := by
  unfold sparsity;split_ifs
  · exact exp_le_one_iff.mpr (z.neg i).le
  · exact le_rfl

theorem radii (hw : 2^(r+3) < w 0) (hm : -M ≤ u) :
    z.box.Radii u (pad z.v) z.sparsity M 2 (exp (-1)) := by
  refine ⟨rfl,hm,by norm_num,exp_pos _,(exp_le_exp.mpr (z.large_head hw)).trans
    (z.radius_le 0),z.sparsity_pos,z.sparsity_le,fun i hi => ?_,fun i => ?_⟩
  · exact ite_eq_left hi
  change log (z.sparsity i)-2/(steps z.v i:ℝ) ≤ z.v i
  have hs : (0:ℝ) < steps z.v i := by exact_mod_cast steps_pos z.neg i
  unfold sparsity
  split_ifs with hi
  · have he := step_decay z.neg i (m:=steps z.v i-1) (Nat.sub_lt (steps_pos z.neg i) zero_lt_one)
    rw [Nat.cast_sub (show 1 ≤ steps z.v i from steps_pos z.neg i),Nat.cast_one] at he
    have ht : (2:ℝ) ≤ steps z.v i := by exact_mod_cast hi
    have hh := mul_le_mul_of_nonpos_right ht (z.neg i).le
    rw [log_one,sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ hs]
    linarith only [he,hh]
  · rw [log_exp]
    exact sub_le_self _ (by positivity)

theorem pad_log (α : Atom (r+2) d) :
    affineColorLog α u (pad z.v) = logAt α u z.v :=
  Box.Rectangle.affine_of_succ _ _ _ rfl

theorem atom_lt (α : Atom (r+2) d) (hα : α ∈ parts (r+2) d 2) :
    Box.atomRadius u (pad z.v) α < 1 := by
  rw [Box.atomRadius,z.pad_log]
  exact exp_lt_one_iff.mpr (logAt_neg z.count z.neg (nonsingleton _ _ α hα))

theorem angle_bound (hw : 2^(r+3) < w 0) (hm : -M ≤ u)
    (ψ : ℝ) (φ : Fin (r+2) → ℝ) (hφ : ∀ i, |φ i| ≤ π) (hψ : |ψ| ≤ π) :
    ‖Box.complexEuler (parts (r+2) d 2) u (pad z.v) ψ (pad φ)‖ /
      Box.realEuler (parts (r+2) d 2) u (pad z.v) ≤
    exp (-(z.box.damping M 2 (exp (-1)) (2^(r+2)) * volume z.v *
      z.box.phaseSize ψ (pad φ) z.sparsity)) := by
  have he := filled_size z.neg z.fits
  rw [Box.Rectangle.card_grid,Nat.cast_prod] at he
  exact z.box.colorbox (covers z.neg z.fits) (z.radii hw hm) (by positivity)
    he z.atom_lt rfl hφ hψ

end
end Foulkes.FixedScale.Spatial.Saddle
