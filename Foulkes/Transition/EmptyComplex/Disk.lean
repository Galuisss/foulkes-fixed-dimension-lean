import Foulkes.Transition.EmptyComplex.Equations
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue

namespace Foulkes.FixedScale.Transition.EmptyComplex

open Set Metric Real
noncomputable section

variable {r : ℕ}

/-- Geometric slack of one reference log-radius. -/
def slack (w : Fin (r+2) → ℝ) (i : Fin (r+2)) : ℝ := 1-exp (w i)

theorem slack_pos {w : Fin (r+2) → ℝ} {i : Fin (r+2)} (hw : w i < 0) :
    0 < slack w i := sub_pos.mpr (exp_lt_one_iff.mpr hw)

theorem slack_le_neg (w : Fin (r+2) → ℝ) (i : Fin (r+2)) : slack w i ≤ -w i := by
  unfold slack
  linarith only [add_one_le_exp (w i)]

/-- The actual log-radius polydisc about the real mixed saddle. Its widths
are the reference slacks in each coordinate. -/
def actualDisk (w ν : Fin (r+2) → ℝ) (ρ : ℝ) : Set (Fin (r+2) → ℂ) :=
  {p | ∀ i, ‖p i-(ν i:ℂ)‖ < ρ*slack w i}

def closedDisk (w ν : Fin (r+2) → ℝ) (ρ : ℝ) : Set (Fin (r+2) → ℂ) :=
  {p | ∀ i, ‖p i-(ν i:ℂ)‖ ≤ ρ*slack w i}

theorem isOpen_actualDisk (w ν : Fin (r+2) → ℝ) (ρ : ℝ) : IsOpen (actualDisk w ν ρ) := by
  have he : actualDisk w ν ρ = ⋂ i, (fun p : Fin (r+2) → ℂ => p i) ⁻¹'
      ball (ν i:ℂ) (ρ*slack w i) := by
    ext p
    simp only [actualDisk,mem_ofPred_eq,mem_iInter,mem_preimage,mem_ball,dist_eq_norm]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_ball.preimage (continuous_apply i)

theorem real_mem_actualDisk {w ν : Fin (r+2) → ℝ} (hw : ∀ i, w i < 0) {ρ : ℝ} (hρ : 0 < ρ) :
    (fun i => (ν i:ℂ)) ∈ actualDisk w ν ρ := by
  intro i
  rw [sub_self,norm_zero]
  exact mul_pos hρ (slack_pos (hw i))

theorem actualDisk_subset_closedDisk {w ν : Fin (r+2) → ℝ} (hw : ∀ i, w i < 0)
    {ρ R : ℝ} (hρ : ρ ≤ R) : actualDisk w ν ρ ⊆ closedDisk w ν R :=
  fun _ hp i => (hp i).le.trans (mul_le_mul_of_nonneg_right hρ (slack_pos (hw i)).le)

theorem realPart_le_half {w ν : Fin (r+2) → ℝ} (hw : ∀ i, w i < 0)
    (hν : ∀ i, |ν i-w i| ≤ slack w i/4) {p : Fin (r+2) → ℂ}
    (hp : p ∈ closedDisk w ν (1/8)) (i : Fin (r+2)) : (p i).re ≤ w i/2 := by
  have h := (Complex.re_le_norm (p i-(ν i:ℂ))).trans (hp i)
  rw [Complex.sub_re,Complex.ofReal_re] at h
  linarith only [h,(le_abs_self _).trans (hν i),slack_le_neg w i,(slack_pos (hw i)).le]

theorem axisPerturbation_le {w ν : Fin (r+2) → ℝ} (hν : |ν 0-w 0| ≤ slack w 0/4)
    {p : Fin (r+2) → ℂ} (hp : p ∈ closedDisk w ν (1/8)) : ‖p 0-(ν 0:ℂ)‖ ≤ -ν 0/4 := by
  have h : ‖p 0-(ν 0:ℂ)‖ ≤ 1/8*slack w 0 := hp 0
  linarith only [h,slack_le_neg w 0,(le_abs_self _).trans hν,(abs_nonneg _).trans hν]

theorem mem_actualDisk_relabel_iff (w ν : Fin (r+2) → ℝ) (ρ : ℝ)
    (σ : Equiv.Perm (Fin (r+1))) (p : Fin (r+2) → ℂ) :
    p ∘ Spatial.extend σ ∈ actualDisk (w ∘ Spatial.extend σ) (ν ∘ Spatial.extend σ) ρ ↔
      p ∈ actualDisk w ν ρ := by
  constructor
  · intro h i
    have hi := h ((Spatial.extend σ).symm i)
    simpa only [Function.comp_apply,slack,Equiv.apply_symm_apply] using hi
  · intro h i
    exact h (Spatial.extend σ i)

/-- Cauchy's first derivative bound with analytic data on the closed disc. -/
theorem norm_deriv_le {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hA : AnalyticOnNhd ℂ f (closedBall c R)) (hM : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M) :
    ‖deriv f c‖ ≤ M/R := by
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
  · apply DifferentiableOn.diffContOnCl
    intro z hz
    exact (hA z (closure_ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt
  · intro z hz
    exact hM z (sphere_subset_closedBall hz)

/-- A uniform bound on the larger polydisc controls the movement on the
smaller polydisc by Cauchy's estimate along the complex radial line. -/
theorem norm_sub_center_le {w ν : Fin (r+2) → ℝ}
    {ρ M : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) {f : (Fin (r+2) → ℂ) → ℂ}
    (hA : AnalyticOnNhd ℂ f (closedDisk w ν (1/8)))
    (hM : ∀ z ∈ closedDisk w ν (1/8), ‖f z‖ ≤ M) {p : Fin (r+2) → ℂ}
    (hp : p ∈ actualDisk w ν ρ) :
    ‖f p-f (fun i => (ν i:ℂ))‖ ≤ 16*M*ρ := by
  let V (i : Fin (r+2)) := (p i-(ν i:ℂ))/(ρ:ℂ)
  let L (z : ℂ) (i : Fin (r+2)) := (ν i:ℂ)+z*V i
  have hL (z : ℂ) : AnalyticAt ℂ L z := by
    apply analyticAt_pi_iff.mpr
    intro i
    exact analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have hV (i : Fin (r+2)) : ‖V i‖ ≤ slack w i := by
    change ‖(p i-(ν i:ℂ))/(ρ:ℂ)‖ ≤ _
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ,div_le_iff₀ hρ,mul_comm]
    exact (hp i).le
  have hIn (z : ℂ) (hz : ‖z‖ ≤ 1/8) : L z ∈ closedDisk w ν (1/8) := by
    intro i
    change ‖(ν i:ℂ)+z*V i-(ν i:ℂ)‖ ≤ _
    rw [add_sub_cancel_left,norm_mul]
    exact mul_le_mul hz (hV i) (norm_nonneg _) (by norm_num)
  have hline (z : ℂ) (hz : z ∈ closedBall (0:ℂ) ρ) (u : ℂ)
      (hu : u ∈ closedBall z (1/16)) : L u ∈ closedDisk w ν (1/8) := by
    rw [mem_closedBall_iff_norm,sub_zero] at hz
    rw [mem_closedBall_iff_norm] at hu
    have h := dist_triangle u z 0
    simp only [dist_eq_norm,sub_zero] at h
    exact hIn u (by linarith only [hz,hu,h,hρ'])
  have hder (z : ℂ) (hz : z ∈ closedBall (0:ℂ) ρ) :
      ‖deriv (f ∘ L) z‖ ≤ 16*M := by
    have h := norm_deriv_le (by norm_num : (0:ℝ) < 1/16)
      (fun u hu => (hA (L u) (hline z hz u hu)).comp (hL u))
      (fun u hu => hM (L u) (hline z hz u hu))
    linarith only [h]
  have he : (ρ:ℂ) ∈ closedBall (0:ℂ) ρ := by
    rw [mem_closedBall_iff_norm,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
  have h := (convex_closedBall (0:ℂ) ρ).norm_image_sub_le_of_norm_deriv_le (𝕜:=ℂ)
    (fun z hz => ((hA (L z) (hline z hz z (mem_closedBall_self (by norm_num)))).comp (hL z)).differentiableAt)
    hder (mem_closedBall_self hρ.le) he
  have hL₀ : L 0 = fun i => (ν i:ℂ) := by funext i; simp [L]
  have hLρ : L (ρ:ℂ) = p := by
    funext i
    dsimp [L,V]
    have hn : (ρ:ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    field_simp
    ring
  simpa only [Function.comp_apply,hLρ,hL₀,sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ] using h

end
end Foulkes.FixedScale.Transition.EmptyComplex
