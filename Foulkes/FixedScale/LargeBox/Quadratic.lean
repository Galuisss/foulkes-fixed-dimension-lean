import Foulkes.FixedScale.LargeBox.Separation
import Mathlib.Algebra.Order.Chebyshev

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Foulkes.Finite Real
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A : ℝ}
  (ψ : ℝ) (φ : Fin (r+3) → ℝ)

def quadratic := ∑ α : Atom r d,
  binaryCurvature (affineColorLog α z.u z.v) * (affineColorLog α ψ φ)^2

def diagonal := ψ^2 + ∑ i, z.odds i * (z.span i*φ i.succ)^2

theorem width_ge (i : Fin (r+2)) : (1:ℝ) ≤ z.width i := by
  exact_mod_cast (show 1 ≤ z.width i from (by decide : 1 ≤ 2).trans (le_max_left _ _))

theorem span_width (i : Fin (r+2)) : z.span i ≤ 3*(z.width i:ℝ) := by
  have h : weight x i.succ / (2*n) < z.width i :=
    lt_of_lt_of_le (Nat.lt_floor_add_one _) (by
      change (z.cap i:ℝ)+1 ≤ (z.width i:ℝ)
      exact_mod_cast (show z.cap i + 1 ≤ z.width i from le_max_right _ _))
  unfold span
  rw [show weight x i.succ / n = 2*(weight x i.succ/(2*n)) by ring]
  linarith only [h,z.width_ge i]

theorem curvature_lower (α : Atom r d) :
    exp (affineColorLog α z.u z.v) ≤ binaryCurvature (affineColorLog α z.u z.v) := by
  have he := sub_pos.mpr (exp_lt_one_iff.mpr (z.eqs.2.1 α))
  exact le_div_self (exp_pos _).le (sq_pos_of_pos he)
    (pow_le_one₀ he.le (sub_le_self _ (exp_pos _).le))

theorem loss_quadratic (t : ℝ) :
    z.loss (t*ψ) (fun i => t*φ i) ≤ t^2 * z.quadratic ψ φ := by
  rw [quadratic,mul_sum]
  apply sum_le_sum
  intro α _
  have he : affineColorLog α (t*ψ) (fun i => t*φ i) = t*affineColorLog α ψ φ := by
    simp only [affineColorLog,mul_add,mul_sum,mul_left_comm t]
  have hu : 1-cos (t*affineColorLog α ψ φ) ≤ (t*affineColorLog α ψ φ)^2 := by
    linarith only [Real.one_sub_sq_div_two_le_cos (x:=t*affineColorLog α ψ φ),
      sq_nonneg (t*affineColorLog α ψ φ)]
  rw [lossTerm,he]
  refine (mul_le_mul (z.curvature_lower α) hu (sub_nonneg.mpr (cos_le_one _))
    ((exp_pos _).le.trans (z.curvature_lower _))).trans_eq ?_
  ring

theorem small_multiple : ∃ t : ℝ, 0 < t ∧ |t*ψ| ≤ 1 ∧
    ∀ i, (z.width i:ℝ)*|t*φ i.succ| ≤ 1 := by
  let S := ∑ i, (z.width i:ℝ)*|φ i.succ|
  have hp : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  let t := (1+|ψ|+S)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hh : t*(1+|ψ|+S)=1 := inv_mul_cancel₀ (by positivity)
  refine ⟨t,ht,?_,?_⟩
  · rw [abs_mul,abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (by linarith : |ψ| ≤ 1+|ψ|+S) ht.le).trans_eq hh
  intro i
  rw [abs_mul,abs_of_pos ht,mul_left_comm]
  have hi : (z.width i:ℝ)*|φ i.succ| ≤ S :=
    single_le_sum (f:=fun j => (z.width j:ℝ)*|φ j.succ|) (fun _ _ => by positivity) (mem_univ _)
  exact (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg ψ] :
    (z.width i:ℝ)*|φ i.succ| ≤ 1+|ψ|+S) ht.le).trans_eq hh

theorem diagonal_bound {t : ℝ} (hs : ∀ i, (z.width i:ℝ)*|t*φ i.succ| ≤ 1) :
    t^2 * z.diagonal ψ φ ≤ 9 * z.phaseSize (t*ψ) (fun i => t*φ i) := by
  rw [diagonal,phaseSize,mul_add,mul_add,mul_sum,mul_sum]
  refine add_le_add (by rw [← mul_pow]; nlinarith [sq_nonneg (t*ψ)]) ?_
  apply sum_le_sum
  intro i _
  rw [min_eq_right (hs _),mul_pow _ |t*φ i.succ|,sq_abs]
  have hh := pow_le_pow_left₀ (z.span_pos i).le (z.span_width i) 2
  have hh' := mul_le_mul_of_nonneg_right hh (mul_nonneg (z.odds_pos i).le (sq_nonneg (t*φ i.succ)))
  linarith only [hh']

theorem quadratic_lower (h : z.Regular A) (hφ : φ 0 = 0) :
    (n:ℝ) * z.diagonal ψ φ ≤ (9*A*phaseBound r) * z.quadratic ψ φ := by
  obtain ⟨t,ht,hψ,hs⟩ := z.small_multiple ψ φ
  have h₁ : (1:ℝ) ≤ π := by linarith [pi_gt_three]
  have hc : ∀ i, |t*φ i| ≤ π := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [hφ] using pi_pos.le
    | succ i => exact (le_mul_of_one_le_left (abs_nonneg _) (z.width_ge i)).trans ((hs i).trans h₁)
  have hp := z.phase_loss (t*ψ) (fun i => t*φ i) (by simp [hφ]) hc (hψ.trans h₁)
  have hu := hp.trans (mul_le_mul_of_nonneg_left (z.loss_quadratic ψ φ t)
    (by unfold phaseBound; positivity))
  have hA := zero_lt_one.trans_le h.one
  have hdiag : 0 ≤ z.diagonal ψ φ := add_nonneg (sq_nonneg _) (sum_nonneg
    fun i _ => mul_nonneg (z.odds_pos _).le (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  linarith only [mul_le_mul_of_nonneg_left hu hA.le,
    mul_le_mul_of_nonneg_right h.count (mul_nonneg (sq_nonneg t) hdiag),
    mul_le_mul_of_nonneg_left (z.diagonal_bound ψ φ hs) (mul_nonneg hA.le z.block_pos.le)]

theorem affine_sq {α : Atom r d} (hφ : φ 0 = 0) :
    (affineColorLog α ψ φ)^2 ≤ ((r:ℝ)+3) * (ψ^2 +
      ∑ i : Fin (r+2), ((α.val i.succ:ℝ)*φ i.succ)^2) := by
  let f : Fin (r+3) → ℝ := Fin.cons ψ (fun i : Fin (r+2) => (α.val i.succ:ℝ)*φ i.succ)
  have h := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=f)
  simpa only [f,affineColorLog,Fin.sum_univ_succ (n:=r+2),Fin.cons_zero,Fin.cons_succ,
    hφ,mul_zero,zero_add,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] using h

def upperBound (r : ℕ) (A : ℝ) := max 1 (powerBound r 2 A)

theorem quadratic_upper (h : z.Regular A) (hφ : φ 0 = 0) :
    z.quadratic ψ φ ≤ (curvatureBound A * ((r:ℝ)+3) * upperBound r A) *
      n * z.diagonal ψ φ := by
  let p (α : Atom r d) := exp (affineColorLog α z.u z.v)
  let c := curvatureBound A * ((r:ℝ)+3)
  let L := upperBound r A * n
  have hC := curvatureBound_pos h.one
  have hc : 0 ≤ c := by unfold c; positivity
  have ht (α : Atom r d) : binaryCurvature (affineColorLog α z.u z.v) *
      (affineColorLog α ψ φ)^2 ≤ c * (p α * ψ^2 +
        ∑ i : Fin (r+2), (α.val i.succ:ℝ)^2 * p α * (φ i.succ)^2) := by
    refine (mul_le_mul (z.curvature_upper h α) (affine_sq (α:=α) ψ φ hφ)
      (sq_nonneg _) (mul_nonneg (exp_pos _).le hC.le)).trans_eq ?_
    simp only [c,p,mul_pow,mul_right_comm _ (exp _) (_^2),← sum_mul]
    ring
  have hs := sum_le_sum (s:=univ) fun α _ => ht α
  rw [← mul_sum,sum_add_distrib,← sum_mul,sum_comm (s:=univ) (t:=univ)
    (f:=fun (α : Atom r d) (i : Fin (r+2)) => (α.val i.succ:ℝ)^2 * p α * (φ i.succ)^2)] at hs
  refine hs.trans ?_
  rw [show curvatureBound A * ((r:ℝ)+3) * upperBound r A * n = c * L by unfold c L; ring,
    mul_assoc c L,diagonal,mul_add L,mul_sum (a:=L)]
  apply mul_le_mul_of_nonneg_left _ hc
  refine add_le_add (mul_le_mul_of_nonneg_right
    (z.exp_count.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _))) (sq_nonneg _)) ?_
  apply sum_le_sum
  intro i _
  rw [← sum_mul]
  have hu := mul_le_mul_of_nonneg_right (le_max_right 1 (powerBound r 2 A))
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (z.odds_pos i).le)
  have hh : z.secondMoment i.succ ≤ z.span i^2 * (L*z.odds i) := by
    refine (z.second_marginal h i).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    unfold L upperBound
    simpa only [mul_assoc] using hu
  refine (mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans_eq ?_
  ring

end
end Foulkes.FixedScale.LargeBox.Saddle
