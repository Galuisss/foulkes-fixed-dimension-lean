import Foulkes.Transition.EmptyCenter.Basic
import Foulkes.Transition.CountSpatialSymmetry
import Foulkes.Transition.EmptyComplex.Equations

namespace Foulkes.FixedScale.Transition.EmptySign

open Finset Real Spatial EmptyCenter
noncomputable section

variable {r : ℕ}

def complexInsertion (a b : ℕ) (p : Fin (r+2) → ℂ) (s ξ : ℂ) : ℂ :=
  complexCountInsertion a b (p 0) (fun i => Complex.exp (p i)) (Complex.exp ξ) 0 s

theorem complexInsertion_relabel (a b : ℕ) (σ : Equiv.Perm (Fin (r+1)))
    (p : Fin (r+2) → ℂ) (s ξ : ℂ) :
    complexInsertion a b (p ∘ Spatial.extend σ) s ξ = complexInsertion a b p s ξ := by
  unfold complexInsertion
  exact complexCountInsertion_relabel σ (p 0) (fun i => Complex.exp (p i)) (Complex.exp ξ) 0 s

theorem complexInsertion_relabel_move (a b : ℕ) (σ : Equiv.Perm (Fin (r+1)))
    (p : Fin (r+2) → ℂ) (φ : Fin (r+2) → ℝ) (s ξ : ℂ) :
    complexInsertion a b (move (p ∘ Spatial.extend σ) (φ ∘ Spatial.extend σ)) s ξ =
      complexInsertion a b (move p φ) s ξ :=
  complexInsertion_relabel a b σ (move p φ) s ξ

theorem one_sub_slit_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1-z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_of_norm_lt_one (z:= -z)
  simpa using hz

theorem log_one_sub_diff_le {z z' : ℂ} (hz : ‖z‖ ≤ 1/2) (hz' : ‖z'‖ ≤ 1/2) :
    ‖Complex.log (1-z')-Complex.log (1-z)‖ ≤ 2*‖z'-z‖ := by
  let S := Metric.closedBall (0:ℂ) (1/2:ℝ)
  have hderiv (x : ℂ) (hx : x ∈ S) :
      HasDerivWithinAt (fun v : ℂ => Complex.log (1-v)) (-(1-x)⁻¹) S x := by
    have hx' : ‖x‖ ≤ 1/2 := by simpa [S,dist_zero_right] using hx
    have hc := Complex.hasDerivAt_log (one_sub_slit_of_norm_lt_one (hx'.trans_lt one_half_lt_one))
    have hd : HasDerivAt (fun v : ℂ => 1-v) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have h := (hc.comp x hd).hasDerivWithinAt (s:=S)
    change HasDerivWithinAt (fun v : ℂ => Complex.log (1-v)) ((1-x)⁻¹ * -1) S x at h
    simpa only [mul_neg,mul_one] using h
  have hd (x : ℂ) (hx : x ∈ S) : ‖-(1-x)⁻¹‖ ≤ 2 := by
    have hx' : ‖x‖ ≤ 1/2 := by simpa [S,dist_zero_right] using hx
    have hb : 1-‖x‖ ≤ ‖1-x‖ := by simpa only [norm_one] using norm_sub_norm_le (1:ℂ) x
    rw [norm_neg,norm_inv,← one_div,div_le_iff₀ (by linarith : 0 < ‖1-x‖)]
    linarith
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hd (convex_closedBall (0:ℂ) (1/2:ℝ)) (by simpa [S,dist_zero_right] using hz) (by simpa [S,dist_zero_right] using hz')

theorem analyticAt_complexInsertion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {p : E → Fin (r+2) → ℂ} {s ξ : E → ℂ}
    (hp : AnalyticAt ℂ p x) (hs : AnalyticAt ℂ s x) (hξ : AnalyticAt ℂ ξ x)
    {a b : ℕ} (hab : a ≤ b) (hp₀ : (p x 0).re < 0)
    (hAxis : ∀ j ∈ range (b-a), (p x 0*((a:ℂ)+j+1-s x)).re < 0)
    (hcolorA : ∀ i : PositiveAlphabet r a, (ξ x+spatialLog i (p x)).re < 0)
    (hcolorB : ∀ i : PositiveAlphabet r b, (ξ x+spatialLog i (p x)).re < 0) :
    AnalyticAt ℂ (fun y => complexInsertion a b (p y) (s y) (ξ y)) x := by
  have hpot {v : E → ℂ} (hv : AnalyticAt ℂ v x) (hv' : (v x).re < 0) :
      AnalyticAt ℂ (fun y => Complex.log (1-Complex.exp (v y))) x :=
    (analyticAt_const.sub (analyticAt_cexp.comp hv)).clog
      (one_sub_slit_of_norm_lt_one (by change ‖Complex.exp (v x)‖ < 1; rw [Complex.norm_exp]; exact exp_lt_one_iff.mpr hv'))
  have hAxis₀ : AnalyticAt ℂ (fun y => axisNumeratorAt (p y 0) (b-a) a 0 0) x := by
    apply ContDiffAt.analyticAt
    apply ContDiffAt.sum
    intro j hj
    have h := (analyticAt_pi_iff.mp hp) 0
    simp only [Complex.ofReal_zero,sub_zero]
    apply (hpot (h.mul analyticAt_const) ?_).contDiffAt
    change (p x 0*((a:ℂ)+j+1)).re < 0
    have he : (p x 0*((a:ℂ)+j+1)).re = (p x 0).re*((a:ℝ)+j+1) := by
      simp [Complex.mul_re]
    rw [he]
    exact mul_neg_of_neg_of_pos hp₀ (by positivity)
  have hAxis₁ : AnalyticAt ℂ (fun y => axisNumeratorAt (p y 0) (b-a) a 0 (s y)) x := by
    apply ContDiffAt.analyticAt
    apply ContDiffAt.sum
    intro j hj
    simp only [Complex.ofReal_zero,sub_zero]
    exact (hpot (((analyticAt_pi_iff.mp hp) 0).mul (analyticAt_const.sub hs))
      (hAxis j hj)).contDiffAt
  have hCol (d : ℕ) (hd : ∀ i : PositiveAlphabet r d, (ξ x+spatialLog i (p x)).re < 0) :
      AnalyticAt ℂ (fun y => complexPositiveCountPressure d (fun i => Complex.exp (p y i))
        (Complex.exp (ξ y))) x := by
    have hE (y : E) (i : PositiveAlphabet r d) : Complex.exp (ξ y)*positiveWeight
        (fun j => Complex.exp (p y j)) i = Complex.exp (ξ y+spatialLog i (p y)) := by
      simp only [spatialLog,positiveWeight,Complex.exp_add,Complex.exp_sum,Complex.exp_nat_mul]
    simp only [complexPositiveCountPressure,hE]
    apply ContDiffAt.analyticAt
    apply ContDiffAt.sum
    intro i _
    have hL : AnalyticAt ℂ (fun y => spatialLog i (p y)) x := by
      apply ContDiffAt.analyticAt
      apply ContDiffAt.sum
      intro k _
      exact (analyticAt_const.mul ((analyticAt_pi_iff.mp hp) k)).contDiffAt
    exact ((hpot (hξ.add hL) (hd i)).neg).contDiffAt
  simp only [complexInsertion,complexCountInsertion,axisLogComplex_swap _ hab]
  exact (hAxis₀.sub hAxis₁).sub ((hCol b hcolorB).sub (hCol a hcolorA))

end
end Foulkes.FixedScale.Transition.EmptySign
