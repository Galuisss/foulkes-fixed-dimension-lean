import Foulkes.Transition.EmptyTaylor.Cauchy
import Foulkes.Transition.EmptyComplex.Equations

namespace Foulkes.FixedScale.Transition.EmptyTaylor

open Finset Real
noncomputable section

variable {r : ℕ}

/-- The existing count displacement slot extends the count center to
the complex stationary point. -/
def axisPressure (x : Configuration r) (p s : ℂ) (t : ℝ) : ℂ :=
  complexMixedAxisPressure x p t 0 s

def axisDifference (x : Configuration r) (p s : ℂ) : ℂ :=
  axisLogComplex p x.a x.b 0 s-axisLogComplex p x.b x.a 0 s

def multiplier (x : Configuration r) (p s ξ : ℂ) (t : ℝ) (u : ℂ) : ℂ :=
  Complex.exp (axisPressure x p (s+u) t-axisPressure x p s t-ξ*u)

def insertionMultiplier (x : Configuration r) (p s ξ : ℂ) (t : ℝ) (u : ℂ) : ℂ :=
  multiplier x p s ξ t u * axisDifference x p (s+u)

def atomBound (p s : ℂ) (n : ℕ) (R : ℝ) : ℝ :=
  exp ((p*((n:ℂ)+1-s)).re+‖p‖*R)

theorem numerator_atom_bound (p s : ℂ) (n i : ℕ) {R : ℝ} {u : ℂ} (hu : ‖u‖ ≤ R) :
    ‖Complex.exp (p*((n:ℂ)+i+1-(s+u)))‖ ≤ atomBound p s n R * exp p.re^i := by
  rw [Complex.norm_exp,atomBound,← exp_nat_mul,← exp_add]
  apply exp_le_exp.mpr
  rw [show p*((n:ℂ)+i+1-(s+u)) = p*((n:ℂ)+1-s)+(i:ℂ)*p-p*u by ring]
  have he : ((i:ℂ)*p).re = (i:ℝ)*p.re := by simp [Complex.mul_re]
  simp only [Complex.sub_re,Complex.add_re,he]
  have h := (neg_le_abs (p*u).re).trans (Complex.abs_re_le_norm (p*u))
  rw [norm_mul] at h
  have hm := mul_le_mul_of_nonneg_left hu (norm_nonneg p)
  linarith only [h,hm]

theorem numerator_holomorphic {p : ℂ} (hp : p.re < 0) (s : ℂ) (d n : ℕ) {R : ℝ}
    (hsmall : atomBound p s n R ≤ 1/2) :
    DifferentiableOn ℂ (fun u => axisNumeratorAt p d n 0 (s+u)) (Metric.closedBall 0 R) := by
  intro u hu
  have hU : ‖u‖ ≤ R := by simpa using hu
  apply DifferentiableAt.differentiableWithinAt
  simp only [axisNumeratorAt,Complex.ofReal_zero,sub_zero]
  apply DifferentiableAt.fun_sum
  intro i _
  have hcap := (numerator_atom_bound p s n i hU).trans
    ((mul_le_of_le_one_right (exp_pos _).le (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr hp.le))).trans hsmall)
  have hslit : 1-Complex.exp (p*((n:ℂ)+i+1-(s+u))) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one (z:=-Complex.exp (p*((n:ℂ)+i+1-(s+u)))) (by
      rw [norm_neg]
      exact hcap.trans_lt one_half_lt_one)
  have hd : DifferentiableAt ℂ (fun u : ℂ => 1-Complex.exp (p*((n:ℂ)+i+1-(s+u)))) u := by fun_prop
  exact (Complex.differentiableAt_log hslit).comp u hd

theorem numerator_norm_le {p : ℂ} (hp : p.re < 0) (s : ℂ) (d n : ℕ) {R : ℝ}
    (hsmall : atomBound p s n R ≤ 1/2) {u : ℂ} (hu : ‖u‖ ≤ R) :
    ‖axisNumeratorAt p d n 0 (s+u)‖ ≤
      (3/2)*atomBound p s n R*(∑ i ∈ range d, exp p.re^i) := by
  simp only [axisNumeratorAt,Complex.ofReal_zero,sub_zero]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have hU := numerator_atom_bound p s n i hu
  have hcap := hU.trans ((mul_le_of_le_one_right (exp_pos _).le
    (pow_le_one₀ (exp_pos _).le (exp_le_one_iff.mpr hp.le))).trans hsmall)
  have hlog := Complex.norm_log_one_add_half_le_self
    (z:=-Complex.exp (p*((n:ℂ)+i+1-(s+u)))) (by rwa [norm_neg])
  rw [← sub_eq_add_neg,norm_neg] at hlog
  rw [mul_assoc]
  exact hlog.trans (mul_le_mul_of_nonneg_left hU (by norm_num))

theorem numerator_norm_le_infinite {p : ℂ} (hp : p.re < 0) (s : ℂ) (d n : ℕ) {R : ℝ}
    (hsmall : atomBound p s n R ≤ 1/2) {u : ℂ} (hu : ‖u‖ ≤ R) :
    ‖axisNumeratorAt p d n 0 (s+u)‖ ≤ (3/2)*atomBound p s n R/(1-exp p.re) := by
  refine (numerator_norm_le hp s d n hsmall hu).trans ?_
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by unfold atomBound; positivity)
  rw [← tsum_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr hp)]
  exact (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr hp)).sum_le_tsum _
    (fun _ _ => pow_nonneg (exp_pos _).le _)

theorem atomBound_mono_degree {p : ℂ} (hp : p.re ≤ 0) (s : ℂ) {a b : ℕ}
    (hab : a ≤ b) (R : ℝ) : atomBound p s b R ≤ atomBound p s a R := by
  unfold atomBound
  apply exp_le_exp.mpr
  rw [show p*((b:ℂ)+1-s) = p*((a:ℂ)+1-s)+p*((b:ℂ)-a) by ring,Complex.add_re]
  have he : (p*((b:ℂ)-a)).re = p.re*((b:ℝ)-a) := by simp [Complex.mul_re]
  rw [he]
  have hd : (a:ℝ) ≤ b := by exact_mod_cast hab
  linarith only [mul_nonpos_of_nonpos_of_nonneg hp (sub_nonneg.mpr hd)]

theorem axisDifference_cancel (x : Configuration r) (p s : ℂ) :
    axisDifference x p s =
      axisNumeratorAt p (x.b-x.a) x.a 0 0-axisNumeratorAt p (x.b-x.a) x.a 0 s :=
  axisLogComplex_swap p x.a_le_b 0 s

theorem axisDifference_disk_bound (x : Configuration r) {p s : ℂ} (hp : p.re < 0) {R : ℝ}
    (h₀ : atomBound p 0 x.a 0 ≤ 1/2) (h₁ : atomBound p s x.a R ≤ 1/2) :
    DifferentiableOn ℂ (fun u => axisDifference x p (s+u)) (Metric.closedBall 0 R) ∧
    ∀ u ∈ Metric.closedBall (0:ℂ) R, ‖axisDifference x p (s+u)‖ ≤
      (3/2)*(atomBound p 0 x.a 0+atomBound p s x.a R)*
        (∑ i ∈ range (x.b-x.a), exp p.re^i) := by
  simp_rw [axisDifference_cancel]
  refine ⟨(differentiableOn_const _).sub (numerator_holomorphic hp s _ _ h₁),?_⟩
  intro u hu
  have hU : ‖u‖ ≤ R := by simpa using hu
  have h0 := numerator_norm_le hp 0 (x.b-x.a) x.a h₀ (by simp : ‖(0:ℂ)‖ ≤ 0)
  have h1 := numerator_norm_le hp s (x.b-x.a) x.a h₁ hU
  exact (norm_sub_le _ _).trans ((add_le_add (by simpa only [zero_add] using h0) h1).trans_eq (by ring))

end
end Foulkes.FixedScale.Transition.EmptyTaylor
