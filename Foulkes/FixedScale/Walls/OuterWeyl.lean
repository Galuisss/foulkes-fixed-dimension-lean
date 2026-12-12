import Foulkes.FixedScale.Walls.Decay

namespace Foulkes.FixedScale.LargeBox.Saddle
open Filter Topology Equiv Finset Real Walls MeasureTheory
open scoped Classical
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d)
    {A C : ℝ}

def exterior (A C : ℝ) := 2+4*curvatureBound A*C^2

theorem exterior_pos (hA : 1 ≤ A) : 0 < exterior A C := by
  have := curvatureBound_pos hA
  unfold exterior; positivity

theorem exterior_pair (h : z.Regular A) (ha : r+3 ≤ x.a)
    (hd : (d:ℝ) ≤ C*n) (φ : Phases r) {i j : Fin (r+3)} (hij : i < j) :
    ‖leg φ z.basePoint i - leg φ z.basePoint j‖ ≤
      exterior A C * (n:ℝ)^3 * z.gap i j := by
  have hi (l) : ‖leg φ z.basePoint l‖ = exp (z.v l) := by
    rw [leg,norm_mul,norm_chord,mul_one,basePoint,Complex.norm_exp,Complex.ofReal_re]
  refine (norm_sub_le _ _).trans ?_
  rw [hi,hi]
  have hb := curvatureBound_pos h.one
  have hn := z.n_pos
  have hp := z.d_pos
  have hl := (div_le_iff₀ (by positivity : 0 < curvatureBound A*((d:ℝ)^2*n))).mp (z.gap_min h ha hij)
  have hu := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg d) hd 2)
    (mul_nonneg hb.le hn.le)
  have H : 1/2 ≤ (z.v i-z.v j)*(curvatureBound A*C^2*(n:ℝ)^3) := by
    linarith only [hl,mul_le_mul_of_nonneg_left hu (sub_pos.mpr (z.v_strict h hij)).le]
  have hg : exp (z.v j)*(z.v i-z.v j) ≤ z.gap i j := by
    have ht := z.gap_growth i j
    unfold gap at *; linarith only [ht]
  have H' := mul_le_mul_of_nonneg_left H (exp_pos (z.v j)).le
  have hs := mul_le_mul_of_nonneg_right hg
    (by positivity : 0 ≤ curvatureBound A*C^2*(n:ℝ)^3)
  have hi' := le_mul_of_one_le_left (z.gap_pos h hij).le (one_le_pow₀ (n:=3) z.n_one)
  unfold exterior
  have hEq : z.gap i j = exp (z.v i)-exp (z.v j) := rfl
  linarith only [H',hs,hi',hEq,z.gap_pos h hij]

theorem exterior_product (h : z.Regular A) (ha : r+3 ≤ x.a)
    (hd : (d:ℝ) ≤ C*n) (φ : Phases r) :
    ‖z.weyl φ‖ ≤ (exterior A C * (n:ℝ)^3)^(pairs (r+3)).card * z.leading := by
  rw [← z.weylPoly_base,weylPoly,vandermondeFactor,
    ← prod_pairs (fun i j => leg φ z.basePoint i-leg φ z.basePoint j),
    norm_prod,leading,← prod_pairs z.gap,← prod_const,← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ he =>
    z.exterior_pair h ha hd φ (mem_pairs.mp he)

theorem exterior_permuted (h : z.Regular A) (ha : r+3 ≤ x.a)
    (hd : (d:ℝ) ≤ C*n) (φ : Phases r) (σ : Perm (Fin (r+3))) :
    ‖weylPoly φ (z.basePoint ∘ σ)‖ ≤
      (exterior A C * (n:ℝ)^3)^(pairs (r+3)).card * z.leading := by
  rw [z.weylPoly_permute]
  rcases Int.units_eq_one_or σ.sign with hs|hs <;>
    simpa [hs] using z.exterior_product h ha hd (φ ∘ σ.symm)

end
end Foulkes.FixedScale.LargeBox.Saddle
