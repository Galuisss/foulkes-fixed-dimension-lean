import Foulkes.FixedScale.Walls.Radius

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Foulkes.Finite Real Walls
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A δ : ℝ}
    {p : Fin (r+3) → ℂ}

def tilted (A : ℝ) (α : Atom r d) := exp (affineColorLog α z.u z.v + z.distance α/(16*A))

theorem scale_slack (hA : 1 ≤ A) (hδ : Small r A δ) : δ*((r:ℝ)+3) ≤ 1 := by
  have ha := zero_lt_one.trans_le hA
  linarith only [hδ.pole, inv_le_one_of_one_le₀ hA,show 0 ≤ δ*(8*A*(r+3)) by
    have := hδ.pos; positivity]

theorem deformed_upper (hA : 1 ≤ A) (hδ : Small r A δ) (hp : p ∈ disk z.v z.inverseLength δ)
    (α : Atom r d) :
    exp (affineColorLog α z.u z.v + ‖z.increment p α‖) *
      exp (z.distance α/(32*A)) ≤ exp 1 * z.tilted A α := by
  have ha := zero_lt_one.trans_le hA
  have ht : δ*z.distance α ≤ z.distance α/(32*A) := by
    rw [le_div_iff₀ (by positivity),mul_right_comm]
    exact mul_le_of_le_one_left (z.distance_nonneg α) hδ.scale
  rw [tilted,← exp_add,← exp_add,exp_le_exp]
  have he : z.distance α/(16*A) = 2*(z.distance α/(32*A)) := by field_simp; ring
  linarith only [he,ht,scale_slack hA hδ,z.increment_bound hδ.pos.le hp α]

def deformConstant (r : ℕ) (A : ℝ) := ((r:ℝ)+3+32*A)*exp 1

theorem deform_linear (hA : 1 ≤ A) (hδ : Small r A δ) (hp : p ∈ disk z.v z.inverseLength δ)
    (α : Atom r d) :
    ‖z.increment p α‖ * exp (affineColorLog α z.u z.v + ‖z.increment p α‖) ≤
      δ*deformConstant r A*z.tilted A α := by
  have ha := zero_lt_one.trans_le hA
  have hd := hδ.pos
  have ht : z.distance α ≤ 32*A*exp (z.distance α/(32*A)) := by
    rw [mul_comm,← div_le_iff₀ (by positivity)]
    linarith only [Real.add_one_le_exp (z.distance α/(32*A))]
  have hk := mul_le_mul_of_nonneg_left
    (one_le_exp_iff.mpr (div_nonneg (z.distance_nonneg α) (by positivity : 0 ≤ 32*A)))
    (by positivity : 0 ≤ (r:ℝ)+3)
  have he : ‖z.increment p α‖ ≤
      δ * (((r:ℝ)+3+32*A)*exp (z.distance α/(32*A))) :=
    (z.increment_bound hd.le hp α).trans (mul_le_mul_of_nonneg_left
      (by linarith only [ht,hk]) hd.le)
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [deformConstant]
  linarith only [mul_le_mul_of_nonneg_left (z.deformed_upper hA hδ hp α)
    (by positivity : 0 ≤ δ*((r:ℝ)+3+32*A))]

theorem tilt_sum (h : z.Regular A) :
    ∑ α, z.tilted A α ≤ momentBound r*n := by
  have hp := zero_lt_one.trans_le h.one
  refine le_trans ?_ (z.moment h.one h.count)
  exact sum_le_sum (fun α _ => exp_le_exp.mpr (add_le_add le_rfl
    (div_le_div_of_nonneg_left (z.distance_nonneg α) (by positivity) (by linarith))))

def tiltConstant (r : ℕ) (A : ℝ) := max (momentBound r) (powerBound r 2 A)

theorem tilt_sq (h : z.Regular A) (ψ : ℝ) (φ : Fin (r+3) → ℝ) (hφ : φ 0 = 0) :
    ∑ α, z.tilted A α * (affineColorLog α ψ φ)^2 ≤
      ((r:ℝ)+3) * (tiltConstant r A * n * z.diagonal ψ φ) := by
  let K := tiltConstant r A * n
  have ht (α : Atom r d) : z.tilted A α * (affineColorLog α ψ φ)^2 ≤
      ((r:ℝ)+3) * (z.tilted A α * ψ^2 +
        ∑ i, (z.normalized α i ^ 2 * z.tilted A α) * (z.span i * φ i.succ)^2) := by
    refine (mul_le_mul_of_nonneg_left (affine_sq (α:=α) ψ φ hφ) (exp_pos _).le).trans_eq ?_
    change z.tilted A α * _ = _
    rw [mul_left_comm,mul_add,mul_sum]
    congr 2
    apply sum_congr rfl
    intro i _
    rw [normalized,div_pow,mul_pow (z.span i),mul_pow]
    field_simp [(z.span_pos i).ne']
  have hs := sum_le_sum (s:=univ) fun α _ => ht α
  rw [← mul_sum,sum_add_distrib,← sum_mul,sum_comm (s:=univ) (t:=univ)
    (f:=fun (α : Atom r d) i => (z.normalized α i ^ 2 * z.tilted A α) * (z.span i * φ i.succ)^2)] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change _ ≤ K*z.diagonal ψ φ
  rw [diagonal,mul_add K,mul_sum (a:=K)]
  have hk : momentBound r * n ≤ K := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  refine add_le_add (mul_le_mul_of_nonneg_right ((z.tilt_sum h).trans hk) (by positivity)) ?_
  apply sum_le_sum
  intro i _
  rw [← sum_mul,← mul_assoc K]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (z.marginal h i (p:=2) (by decide)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) (z.odds_pos _).le)

end
end Foulkes.FixedScale.LargeBox.Saddle
