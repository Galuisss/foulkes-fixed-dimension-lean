import Foulkes.FixedScale.LargeBox.Cubic

namespace Foulkes.FixedScale.Transition

open Finset Real Foulkes.Finite LargeBox LargeBox.Saddle
open scoped BigOperators
noncomputable section

variable {r n d : ℕ} {x : Configuration r}

/-- The actual centered Euler logarithm has a cubic error with the
distance from the count pole displayed explicitly. -/
theorem centeredLog_cubic_of_pole (z : LargeBox.Saddle x n d)
    (ψ : ℝ) (φ : Fin (r+3) → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hpole : ∀ α : Atom r d, exp (affineColorLog α z.u z.v) ≤ 1-ε) :
    ‖z.centeredLog ψ φ + (z.quadratic ψ φ:ℂ)/2‖ ≤ 2/ε^3 *
      ∑ α : Atom r d, exp (affineColorLog α z.u z.v)*|affineColorLog α ψ φ|^3 := by
  rw [z.expansion,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum (fun α _ => ?_))
  have hp : ‖(exp (affineColorLog α z.u z.v):ℂ)‖ = exp (affineColorLog α z.u z.v) := by
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  have hα := AtomLog.taylor (affineColorLog α ψ φ) (hp.trans_lt (exp_lt_one_iff.mpr (z.eqs.2.1 α)))
  rw [hp] at hα
  refine hα.trans ?_
  calc
    _ ≤ 2*exp (affineColorLog α z.u z.v)/ε^3*|affineColorLog α ψ φ|^3 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
        (pow_pos hε 3) (pow_le_pow_left₀ hε.le (by linarith [hpole α]) _)) (by positivity)
    _ = _ := by ring

/-- Coordinatewise third-moment bounds may be applied at the
anisotropic scales independently of the count-pole estimate. -/
theorem centeredLog_cubic_of_moments (z : LargeBox.Saddle x n d)
    (ψ : ℝ) (φ : Fin (r+3) → ℝ) (hφ : φ 0 = 0) {ε : ℝ} (hε : 0 < ε)
    (hpole : ∀ α : Atom r d, exp (affineColorLog α z.u z.v) ≤ 1-ε)
    (M₀ : ℝ) (M : Fin (r+2) → ℝ)
    (hM₀ : (∑ α : Atom r d, exp (affineColorLog α z.u z.v)) ≤ M₀)
    (hM : ∀ i, (∑ α : Atom r d, exp (affineColorLog α z.u z.v)*(α.val i.succ:ℝ)^3) ≤ M i) :
    ‖z.centeredLog ψ φ + (z.quadratic ψ φ:ℂ)/2‖ ≤ 2/ε^3*((r:ℝ)+3)^3 *
      (M₀*|ψ|^3+∑ i, M i*|φ i.succ|^3) := by
  let p (α : Atom r d) := exp (affineColorLog α z.u z.v)
  have ha (α : Atom r d) : |affineColorLog α ψ φ|^3 ≤ ((r:ℝ)+3)^3 *
      (|ψ|^3 + ∑ i : Fin (r+2), (α.val i.succ:ℝ)^3*|φ i.succ|^3) := by
    let f : Fin (r+3) → ℝ := Fin.cons ψ (fun i : Fin (r+2) => (α.val i.succ:ℝ)*φ i.succ)
    have h := LargeBox.Saddle.absolute_sum_cube f
    simp only [f,Fin.sum_univ_succ (n:=r+2),Fin.cons_zero,Fin.cons_succ,Fintype.card_fin,Nat.cast_add,
      Nat.cast_ofNat,affineColorLog,hφ,mul_zero,zero_add,abs_mul,Nat.abs_cast,mul_pow] at h ⊢
    exact h
  have hs (α : Atom r d) :
      p α*|affineColorLog α ψ φ|^3 ≤ ((r:ℝ)+3)^3 *
        (p α*|ψ|^3+∑ i : Fin (r+2), (p α*(α.val i.succ:ℝ)^3)*|φ i.succ|^3) := by
    refine (mul_le_mul_of_nonneg_left (ha α) (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm,mul_add,mul_sum]
    congr 2
    exact sum_congr rfl fun i _ => by ring
  have hs' := sum_le_sum (s:=univ) (fun α _ => hs α)
  rw [← mul_sum,sum_add_distrib,← sum_mul,
    sum_comm (s:=univ) (t:=univ) (f:=fun (α : Atom r d) (i : Fin (r+2)) =>
      (p α*(α.val i.succ:ℝ)^3)*|φ i.succ|^3)] at hs'
  have hB : (∑ α : Atom r d, p α*|affineColorLog α ψ φ|^3) ≤ ((r:ℝ)+3)^3 *
      (M₀*|ψ|^3+∑ i, M i*|φ i.succ|^3) := by
    refine hs'.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right hM₀ (by positivity)) ?_) (by positivity))
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hM i) (by positivity)
  exact (centeredLog_cubic_of_pole z ψ φ hε hpole).trans
    ((mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by ring))

end
end Foulkes.FixedScale.Transition
