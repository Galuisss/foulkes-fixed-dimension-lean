import Foulkes.FixedScale.LargeBox.Expansion

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Foulkes.Finite Real
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A : ℝ}
    (ψ : ℝ) (φ : Fin (r+3) → ℝ)

theorem absolute_sum_cube {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    |∑ i, f i|^3 ≤ (Fintype.card ι:ℝ)^3 * ∑ i, |f i|^3 := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => |f i|) univ_nonempty
  have hs := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=univ) hj)
  rw [sum_const,card_univ,nsmul_eq_mul] at hs
  refine (pow_le_pow_left₀ (abs_nonneg _) hs 3).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (single_le_sum
    (f:=fun i => |f i|^3) (fun _ _ => by positivity) (mem_univ j)) (by positivity)

theorem affine_cube (α : Atom r d) (hφ : φ 0 = 0) :
    |affineColorLog α ψ φ|^3 ≤ ((r:ℝ)+3)^3 * (|ψ|^3 +
      ∑ i : Fin (r+2), z.normalized α i ^ 3 * |z.span i * φ i.succ|^3) := by
  let f : Fin (r+3) → ℝ := Fin.cons ψ (fun i : Fin (r+2) => (α.val i.succ:ℝ)*φ i.succ)
  have he (i) : z.normalized α i ^ 3 * |z.span i * φ i.succ|^3 =
      |(α.val i.succ:ℝ)*φ i.succ|^3 := by
    rw [← mul_pow,← abs_of_nonneg (z.normalized_nonneg α i),← abs_mul,← mul_assoc,normalized,
      div_mul_cancel₀ _ (z.span_pos i).ne']
  simp_rw [he]
  simpa only [f,affineColorLog,Fin.sum_univ_succ (n:=r+2),Fin.cons_zero,Fin.cons_succ,
    hφ,mul_zero,zero_add,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] using
    absolute_sum_cube f

def diagonalCube :=
  |ψ|^3+∑ i, z.odds i * |z.span i * φ i.succ|^3

def thirdBound (r : ℕ) (A : ℝ) :=
  cubicConstant A * ((r:ℝ)+3)^3 * max 1 (powerBound r 3 A)

theorem cubeSum (h : z.Regular A) (hφ : φ 0 = 0) :
    ∑ α : Atom r d, exp (affineColorLog α z.u z.v)*|affineColorLog α ψ φ|^3 ≤
      ((r:ℝ)+3)^3 * (max 1 (powerBound r 3 A)*n * z.diagonalCube ψ φ) := by
  let p (α : Atom r d) := exp (affineColorLog α z.u z.v)
  let K := max 1 (powerBound r 3 A) * n
  have ht (α : Atom r d) : p α * |affineColorLog α ψ φ|^3 ≤
      ((r:ℝ)+3)^3 * (p α * |ψ|^3 +
        ∑ i, (z.normalized α i ^ 3 * p α) * |z.span i * φ i.succ|^3) := by
    refine (mul_le_mul_of_nonneg_left (z.affine_cube ψ φ α hφ) (exp_pos _).le).trans_eq ?_
    change p α * _ = _
    rw [mul_left_comm,mul_add,mul_sum]
    congr 2
    exact sum_congr rfl fun _ _ => by ring
  have hs := sum_le_sum (s:=univ) fun α _ => ht α
  rw [← mul_sum,sum_add_distrib,← sum_mul,sum_comm (s:=univ) (t:=univ)
    (f:=fun (α : Atom r d) i => (z.normalized α i ^ 3 * p α) * |z.span i * φ i.succ|^3)] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change _ ≤ K*z.diagonalCube ψ φ
  rw [diagonalCube,mul_add K,mul_sum (a:=K)]
  have hk : (n:ℝ) ≤ K := le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_left _ _)
  refine add_le_add (mul_le_mul_of_nonneg_right (z.exp_count.trans hk) (by positivity)) ?_
  apply sum_le_sum
  intro i _
  rw [← sum_mul,← mul_assoc K]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hA := zero_lt_one.trans_le h.one
  refine le_trans ?_ ((z.marginal h i (p:=3) (by decide)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) (z.odds_pos _).le))
  apply sum_le_sum
  intro α _
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (le_add_of_nonneg_right
    (div_nonneg (z.distance_nonneg α) (by positivity)))) (pow_nonneg (z.normalized_nonneg _ _) _)

theorem log_gaussian (h : z.Regular A) (hφ : φ 0 = 0) :
    ‖z.centeredLog ψ φ + (z.quadratic ψ φ:ℂ)/2‖ ≤
      thirdBound r A * n * z.diagonalCube ψ φ := by
  refine ((z.cubic ψ φ h).trans (mul_le_mul_of_nonneg_left (z.cubeSum ψ φ h hφ)
    (cubicConstant_pos h.one).le)).trans_eq ?_
  unfold thirdBound; ring

end
end Foulkes.FixedScale.LargeBox.Saddle
