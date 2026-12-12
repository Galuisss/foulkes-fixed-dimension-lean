import Foulkes.FixedScale.Spatial.Sizes
import Foulkes.Transition.Box.CountVariance

namespace Foulkes.FixedScale.Spatial.Saddle
open Finset Real Filter Topology Transition
open LargeBox (Phases)
noncomputable section
variable {r d : ℕ} {w : Fin (r+2) → ℝ} {u M : ℝ} (z : Saddle d w u)

def quadratic (_ : Saddle d w u) (v : Fin (r+2) → ℝ) (ψ : ℝ) (φ : Fin (r+2) → ℝ) :=
  Box.pressureQuadratic (parts (r+2) d 2) u (pad v) ψ (pad φ)

def diagonal (ψ : ℝ) (φ : Fin (r+2) → ℝ) :=
  z.variance*ψ^2 + ∑ i,z.mass i*(width z.v i*φ i)^2

theorem affine_square (v : Fin (r+2) → ℝ) (ψ : ℝ) (φ : Fin (r+2) → ℝ) (α : Atom (r+2) d)
    (hv : ∀ i,v i < 0) :
    logAt α ψ φ ^2 ≤ (r+3:ℝ)*(ψ^2 +
     ∑ i,coordinate v α i ^2*(width v i*φ i)^2) := by
  have he (i) : coordinate v α i ^2 * (width v i*φ i)^2 =
      ((α.val i.succ:ℝ)*pad φ i.succ)^2 := by
    rw [← mul_pow,← mul_assoc,coordinate,mul_assoc _ (slack v i),show slack v i*width v i=1
      from mul_inv_cancel₀ (slack_pos hv i).ne',mul_one]
    rfl
  simp_rw [he]
  rw [← pad_logAt]
  exact LargeBox.Saddle.affine_sq _ _ rfl

theorem quadratic_sum (v : Fin (r+2) → ℝ) (ψ : ℝ) (φ : Fin (r+2) → ℝ)
    (hv : ∀ i,v i < 0) :
    z.quadratic v ψ φ ≤ (r+3:ℝ)*(
       (∑ α ∈ parts (r+2) d 2, binaryCurvature (logAt α u v))*ψ^2 +
       ∑ i,(∑ α ∈ parts (r+2) d 2, binaryCurvature (logAt α u v)*coordinate z.v α i^2)
         *(width z.v i*φ i)^2) := by
  let S := parts (r+2) d 2
  let C := fun α : Atom (r+2) d => binaryCurvature (logAt α u v)
  have ht (α : Atom (r+2) d) (hα : α ∈ S) :
      C α * logAt α ψ φ ^2 ≤ (r+3:ℝ) * (C α * ψ^2 +
        ∑ i, C α*coordinate z.v α i^2*(width z.v i*φ i)^2) := by
    refine (mul_le_mul_of_nonneg_left (affine_square z.v ψ φ α z.neg)
      (curvature_pos (logAt_neg z.count hv (nonsingleton _ _ _ hα))).le).trans_eq ?_
    change C α * _ = _
    rw [mul_left_comm,mul_add,mul_sum]
    congr 2
    exact sum_congr rfl fun _ _ => by ring
  have hh := sum_le_sum ht
  rw [← mul_sum,sum_add_distrib,← sum_mul,sum_comm (s:=S) (t:=univ)
    (f:=fun α i => C α*coordinate z.v α i^2*(width z.v i*φ i)^2)] at hh
  simp only [quadratic,Box.pressureQuadratic,pad_logAt]
  simp_rw [← sum_mul] at hh
  exact hh

def spectralCost (r : ℕ) (M : ℝ) :=
  ((r:ℝ)+3)*max (varianceRatio r M) (4*(momentCost (r+2))^2*lowerConstant r M)

theorem upper_pos (r : ℕ) (M : ℝ) : 0 < spectralCost r M :=
  mul_pos (by positivity) ((varianceRatio_pos _ _).trans_le (le_max_left _ _))

theorem quadratic_upper (hw : 2^(r+3) < w 0) (hm : -M ≤ u)
    {v : Fin (r+2) → ℝ} (hv : ∀ i,v i ≤ inflate z.v i) (ψ : ℝ) (φ : Fin (r+2) → ℝ) :
    z.quadratic v ψ φ ≤ spectralCost r M * z.diagonal ψ φ := by
  let K := max (varianceRatio r M) (4*(momentCost (r+2))^2*lowerConstant r M)
  refine (z.quadratic_sum v ψ φ (fun i => (hv i).trans_lt (inflate_neg z.neg _))).trans ?_
  change _ ≤ (_*K)*_
  rw [mul_assoc _ K,diagonal,mul_add K,mul_sum (a:=K)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add ?_ (sum_le_sum fun i _ => ?_)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((z.variance_inflate hw hm hv).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) z.variance_pos.le)) (sq_nonneg _)
  rw [← mul_assoc K]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (coordinate_covariance (nonsingleton _ _) z.count z.neg i hv).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (z.mass_pos i).le)
  linarith only [mul_le_mul_of_nonneg_left (z.amount_le hw hm i) (sq_nonneg (momentCost (r+2)))]

theorem diagonal_scale (joint : Bool) (v : Phases r) :
    z.diagonal (countPhase joint (z.scale joint v)) (angle (z.scale joint v)) ≤ ∑ i,(v i)^2 := by
  rw [diagonal,Fin.sum_univ_succ (fun i => v i^2)]
  refine add_le_add (z.scaled_count joint v) (sum_le_sum fun i _ => ?_)
  rw [z.angle_eval,div_pow,sq_sqrt (z.mass_pos _).le,mul_div_cancel₀ _ (z.mass_pos _).ne']

end
end Foulkes.FixedScale.Spatial.Saddle
