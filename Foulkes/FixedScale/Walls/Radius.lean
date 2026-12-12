import Foulkes.FixedScale.Walls.Alternation
import Foulkes.FixedScale.Walls.LogShift
import Foulkes.FixedScale.LargeBox.GapUpper
import Foulkes.FixedScale.LargeBox.Region

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Foulkes.Finite Real Walls
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A δ : ℝ}
    {p : Fin (r+3) → ℂ}

def inverseLength (i : Fin (r+3)) := (z.length i)⁻¹

theorem inverseLength_pos (i) : 0 < z.inverseLength i := inv_pos.mpr (z.length_pos i)

theorem inverseLength_mono : Monotone z.inverseLength :=
  fun i j hij => (inv_le_inv₀ (z.length_pos i) (z.length_pos j)).mpr
    (add_le_add le_rfl (div_le_div_of_nonneg_right (weight_sorted x hij) z.n_pos.le))

def increment (p : Fin (r+3) → ℂ) (α : Atom r d) :=
  ∑ i, (α.val i:ℂ) * (p i-z.v i)

def deformed (p : Fin (r+3) → ℂ) (α : Atom r d) :=
  Complex.exp (z.u + ∑ i, (α.val i:ℂ) * p i)

theorem deformed_eq (α : Atom r d) :
    z.deformed p α = Complex.exp (affineColorLog α z.u z.v + z.increment p α) := by
  unfold deformed increment affineColorLog
  simp only [Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,
    mul_sub,sum_sub_distrib]
  congr 1; ring

theorem increment_bound (hδ : 0 ≤ δ) (hp : p ∈ disk z.v z.inverseLength δ) (α : Atom r d) :
    ‖z.increment p α‖ ≤ δ * ((r:ℝ)+3+z.distance α) := by
  have ht : (α.val 0:ℝ) ≤ (r+3:ℝ)*z.length 0 := by
    have htop := z.top_weight
    have ha : (α.val 0:ℝ) ≤ d := by
      exact_mod_cast (
      (single_le_sum (f:=α.val) (fun _ _ => Nat.zero_le _) (mem_univ 0)).trans_eq
        (mem_piAntidiag.mp α.property).1)
    rw [length,mul_add,mul_one,← mul_div_assoc]
    linarith only [ha,(le_div_iff₀ z.n_pos).mpr htop,Nat.cast_nonneg (α:=ℝ) r]
  have he (i) : ‖(α.val i:ℂ) * (p i-z.v i)‖ ≤ δ * ((α.val i:ℝ)/z.length i) := by
    rw [norm_mul,Complex.norm_natCast,div_eq_mul_inv,mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left (hp i) (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => he i)).trans ?_)
  rw [← mul_sum,Fin.sum_univ_succ]
  exact mul_le_mul_of_nonneg_left
    (add_le_add ((div_le_iff₀ (z.length_pos _)).mpr ht) le_rfl) hδ

structure Small (r : ℕ) (A δ : ℝ) : Prop where
  pos : 0 < δ
  scale : δ*(32*A) ≤ 1
  pole : δ*((r:ℝ)+3+8*A*(r+3)) ≤ A⁻¹/2

def maxRadius (A : ℝ) := exp (-A⁻¹/2)

theorem maxRadius_lt (hA : 1 ≤ A) : maxRadius A < 1 := by
  have hp := zero_lt_one.trans_le hA
  exact exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_neg_of_pos (by positivity))

theorem deformed_pole (h : z.Regular A) (hδ : Small r A δ) (hp : p ∈ disk z.v z.inverseLength δ)
    (α : Atom r d) :
    exp (affineColorLog α z.u z.v + ‖z.increment p α‖) ≤ maxRadius A := by
  have hA := zero_lt_one.trans_le h.one
  have hs : z.distance α ≤ 8*A*((r:ℝ)+3 - A⁻¹ - affineColorLog α z.u z.v) := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (by
      linarith only [z.halve_bound h.one h.count α,z.affine_le (halve α),h.pole,
        Nat.cast_nonneg (α:=ℝ) r])
  have hs' : δ*(8*A) ≤ 1 := by linarith only [hδ.scale]
  have ht := mul_le_mul_of_nonneg_left hs hδ.pos.le
  have hn := mul_le_of_le_one_left (sub_nonneg.mpr ((z.affine_le α).trans h.pole)) hs'
  apply exp_le_exp.mpr
  linarith only [hn,ht,hδ.pole,z.increment_bound hδ.pos.le hp α]

theorem deformed_norm (h : z.Regular A) (hδ : Small r A δ) (hp : p ∈ disk z.v z.inverseLength δ)
    (α : Atom r d) : ‖z.deformed p α‖ ≤ maxRadius A := by
  rw [z.deformed_eq,Complex.norm_exp,Complex.add_re,Complex.ofReal_re]
  exact (exp_le_exp.mpr (add_le_add le_rfl (Complex.re_le_norm _))).trans (z.deformed_pole h hδ hp α)

end
end Foulkes.FixedScale.LargeBox.Saddle
