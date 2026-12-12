import Foulkes.FixedScale.Walls.Tilt

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Foulkes.Finite Real Walls
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A δ : ℝ}
    {p : Fin (r+3) → ℂ}

def complexCenter (ψ : ℝ) (φ : Fin (r+3) → ℝ) (p : Fin (r+3) → ℂ) :=
  ∑ α : Atom r d, AtomLog.linear (z.deformed p α) (affineColorLog α ψ φ) 1

def logConstant (r : ℕ) (A : ℝ) := 2 * deformConstant r A / (1-maxRadius A)^3
def perturbation (r : ℕ) (A : ℝ) := logConstant r A * ((r:ℝ)+3) * tiltConstant r A

theorem log_move (h : z.Regular A) (hδ : Small r A δ) (hp : p ∈ disk z.v z.inverseLength δ)
    (ψ : ℝ) (φ : Fin (r+3) → ℝ) (hφ : φ 0 = 0) :
    ‖z.complexCenter ψ φ p - z.centeredLog ψ φ‖ ≤
      δ*perturbation r A*n*z.diagonal ψ φ := by
  have hA := zero_lt_one.trans_le h.one
  have hd := hδ.pos
  have hq := maxRadius_lt h.one
  have hc : 0 < logConstant r A := by
    have := sub_pos.mpr hq
    unfold logConstant deformConstant; positivity
  rw [complexCenter,centeredLog,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (z.tilt_sq h ψ φ hφ)
    (by positivity : 0 ≤ δ*logConstant r A)).trans_eq ?_)
  · rw [mul_sum]
    apply sum_le_sum
    intro α _
    rw [z.deformed_eq]
    refine (AtomLog.shift_bound _ hq (z.deformed_pole h hδ hp α)
      (z.deform_linear h.one hδ hp α)).trans_eq ?_
    unfold logConstant; ring
  · unfold perturbation; ring

structure Admissible (r : ℕ) (A δ : ℝ) : Prop extends Small r A δ where
  error : δ*perturbation r A ≤ damping r A/2

theorem exists_admissible (r : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    ∃ δ, Admissible r A δ := by
  have ha := zero_lt_one.trans_le hA
  have hd := damping_pos (r:=r) hA
  let B := max 1 (perturbation r A)
  have hb : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let a := 1/(32*A)
  let b := A⁻¹/2/((r:ℝ)+3+8*A*(r+3))
  let c := damping r A/2/B
  let δ := min a (min b c)
  have hp : 0 < δ := by unfold δ a b c; positivity
  have hs := min_le_right a (min b c)
  refine ⟨δ,⟨⟨hp,(le_div_iff₀ (by positivity)).mp (min_le_left a (min b c)),
    (le_div_iff₀ (by positivity)).mp (hs.trans (min_le_left b c))⟩,?_⟩⟩
  exact (mul_le_mul_of_nonneg_left (le_max_right 1 (perturbation r A)) hp.le).trans
    ((le_div_iff₀ hb).mp (hs.trans (min_le_right b c)))

theorem deformed_decay (h : z.Regular A) (hδ : Admissible r A δ)
    (hp : p ∈ disk z.v z.inverseLength δ) (ψ : ℝ) (φ : Fin (r+3) → ℝ) (hφ : φ 0 = 0)
    (hs : ∀ i, |φ i| ≤ π) (hψ : |ψ| ≤ π) (hc : z.central φ) :
    ‖Complex.exp (z.complexCenter ψ φ p)‖ ≤ exp (-(damping r A/2)*n*z.diagonal ψ φ) := by
  have ht := z.decay_estimate ψ φ h hφ hs hψ (z.central_diagonal ψ φ hc)
  rw [Complex.norm_exp,exp_le_exp] at ht ⊢
  have he := (Complex.re_le_norm _).trans (z.log_move h hδ.toSmall hp ψ φ hφ)
  rw [Complex.sub_re] at he
  have hu : 0 ≤ z.diagonal ψ φ := add_nonneg (sq_nonneg _)
    (sum_nonneg (fun i _ => mul_nonneg (z.odds_pos _).le (sq_nonneg _)))
  linarith only [he,ht,mul_le_mul_of_nonneg_right hδ.error (mul_nonneg z.n_pos.le hu)]

end
end Foulkes.FixedScale.LargeBox.Saddle
