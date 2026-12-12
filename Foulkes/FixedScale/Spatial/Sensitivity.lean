import Foulkes.FixedScale.Spatial.Separation

namespace Foulkes.FixedScale.Spatial.Saddle
open Finset Real Filter Topology Transition
noncomputable section
variable {r d : ℕ} {w f : Fin (r+2) → ℝ} {u t M : ℝ} (z : Saddle d w u) (y : Saddle d f t)

def support (M : ℝ) (i : Fin (r+2)) :=
  z.box.floorMass M 2 (exp (-1))*z.sparsity i*(Fintype.card z.box.Grid:ℝ)

theorem support_pos (M : ℝ) (i : Fin (r+2)) : 0 < z.support M i :=
  mul_pos (mul_pos (z.box.floorMass_pos _ _ _) (z.sparsity_pos i))
    (Nat.cast_pos.mpr z.box.card_grid_pos)

theorem support_le (M : ℝ) (i : Fin (r+2)) :
    z.box.floorMass M 2 (exp (-1)) * w i ≤
      2^(r+4)*z.support M i*steps z.v i := by
  have hl := load_upper (parts (r+2) d 2) z.count z.neg i
  rw [z.eqs] at hl
  have hu := filled_size z.neg z.fits
  have he := mul_le_mul (mul_le_mul (z.radius_le i) (le_steps z.neg i)
    (zero_le_one.trans (width_ge z.neg i)) (z.sparsity_pos _).le)
    hu (z.volume_pos.le) (mul_nonneg (z.sparsity_pos i).le (by positivity))
  unfold support box
  rw [pow_succ _ (r+3),pow_succ _ (r+2)]
  linarith only [mul_le_mul_of_nonneg_left hl ((filled z.neg z.fits).floorMass_pos M 2 (exp (-1))).le,
    mul_le_mul_of_nonneg_left he ((filled z.neg z.fits).floorMass_pos M 2 (exp (-1))).le]

theorem compare_energy_at {v : Fin (r+2) → ℝ} (htilt : t ≤ 0) (hneg : ∀ i,v i < 0)
    (hw : 2^(r+3) < w 0) (hm : -M ≤ u) (i : Fin (r+2)) :
    z.support M i * ((steps z.v i:ℝ)*|z.v i-v i|)^2 ≤
      2*energy (parts (r+2) d 2) u z.v t v * (4+2*((steps z.v i:ℝ)*|z.v i-v i|)) := by
  have hpv (α : Atom (r+2) d) : affineColorLog α t (pad v) = logAt α t v :=
    Box.Rectangle.affine_of_succ _ _ _ rfl
  let G := z.box
  let S := parts (r+2) d 2
  let D := fun α : Atom (r+2) d => divergence (logAt α u z.v) (logAt α t v)
  let T := fun a : G.Grid => G.shifted i (G.width i) le_rfl a
  let p := G.floorMass M 2 (exp (-1))*z.sparsity i
  let b := (G.width i:ℝ)*|z.v i-v i|
  have hcov : G.Coverage S := covers z.neg z.fits
  have hn (α) (hα : α ∈ S) := And.intro
    (logAt_neg z.count z.neg (nonsingleton _ _ α hα))
    (logAt_neg htilt hneg (nonsingleton _ _ α hα))
  have hf (F : G.Grid → Atom (r+2) d) (hF : Function.Injective F) (hS : ∀ a,F a ∈ S) :
      ∑ a,D (F a) ≤ energy S u z.v t v := by
    rw [← sum_image hF.injOn]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun a _ => hS a)
      fun α hα _ => divergence_nonneg (hn α hα).1 (hn α hα).2
  have h₁ := hf _ G.base_injective hcov.1
  have h₂ := hf T (G.shifted_injective i le_rfl) (hcov.2.2 i _ le_rfl)
  have he (a : G.Grid) : p*b^2 ≤ (D (G.base a)+D (T a))*(4+2*b) := by
    have hbase := hn _ (hcov.1 a)
    have ht := hn _ (hcov.2.2 i _ le_rfl a)
    have hr := G.radii_weights (z.radii hw hm)
    have hl : p ≤ exp (logAt (G.base a) u z.v) := by
      rw [← z.pad_log]
      exact (mul_le_of_le_one_right (G.floorMass_pos _ _ _).le (z.sparsity_le i)).trans (hr.base a)
    have hu : p ≤ exp (logAt (T a) u z.v) := by
      rw [← z.pad_log]
      exact hr.shifted i _ le_rfl a
    have hd : |(logAt (T a) u z.v-logAt (T a) t v)-
        (logAt (G.base a) u z.v-logAt (G.base a) t v)| = b := by
      rw [← z.pad_log,← hpv,← z.pad_log,← hpv]
      unfold T
      rw [G.affine_shifted _ _ rfl,G.affine_shifted _ _ rfl]
      change |(_+(G.width i:ℝ)*z.v i-(_+(G.width i:ℝ)*v i))-(_-_)| = _
      unfold b
      conv_rhs => rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (G.width i)),← abs_mul]
      congr 1;ring
    have h := divergence_pair hbase.1 hbase.2 ht.1 ht.2
      (mul_nonneg (G.floorMass_pos _ _ _).le (z.sparsity_pos i).le) hl hu
    rw [hd] at h
    exact h
  have ht := sum_le_sum (s:=univ) fun a _ => he a
  rw [sum_const,card_univ,nsmul_eq_mul,← sum_mul,sum_add_distrib] at ht
  change p*(Fintype.card G.Grid:ℝ)*b^2 ≤ 2*energy S u z.v t v*(4+2*b)
  have hb : 0 ≤ b := by unfold b;positivity
  linarith only [ht,mul_le_mul_of_nonneg_right (add_le_add h₁ h₂)
    (by positivity : 0 ≤ 4+2*b)]

theorem compare_energy (hw : 2^(r+3) < w 0) (hm : -M ≤ u) (i : Fin (r+2)) :
    z.support M i * ((steps z.v i:ℝ)*|z.v i-y.v i|)^2 ≤
      2*energy (parts (r+2) d 2) u z.v t y.v * (4+2*((steps z.v i:ℝ)*|z.v i-y.v i|)) :=
  z.compare_energy_at y.count y.neg hw hm i

end
end Foulkes.FixedScale.Spatial.Saddle
