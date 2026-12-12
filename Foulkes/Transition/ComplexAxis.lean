import Foulkes.PaperLib.Cauchy
import Foulkes.Transition.AxisSeries
import Foulkes.Transition.RealCount
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace Foulkes.FixedScale.Transition

open Finset Real Filter Topology
open scoped BigOperators
noncomputable section

/-- The numerator logarithm of the zero-color Gaussian binomial, with
a real count center s and complex count displacement u. -/
def axisNumeratorAt (p : ℂ) (d n : ℕ) (s : ℝ) (u : ℂ) : ℂ :=
  ∑ i ∈ range d, Complex.log (1-Complex.exp (p*((n:ℂ)+i+1-s-u)))

/-- Complex continuation of the zero-color factor on its spatial contour. -/
def axisLogComplex (p : ℂ) (d n : ℕ) (s : ℝ) (u : ℂ) : ℂ :=
  axisNumeratorAt p d n s u-axisNumeratorAt p d 0 0 0

theorem geometricComplete_eq_exp_axisLogComplex {p : ℂ} (hp : p.re < 0) (d n j : ℕ)
    (hj : j ≤ n) :
    geometricComplete (Complex.exp p) d (n-j) = Complex.exp (axisLogComplex p d n j 0) := by
  have hb : ‖Complex.exp p‖ < 1 := by rw [Complex.norm_exp]; exact exp_lt_one_iff.mpr hp
  have hq (i : ℕ) : (Complex.exp p)^(i+1) ≠ 1 := by
    intro hi
    have hnorm := congrArg norm hi
    rw [norm_pow,norm_one] at hnorm
    exact (pow_lt_one₀ (norm_nonneg _) hb (Nat.succ_ne_zero i)).ne hnorm
  rw [geometricComplete_eq_qBinomial hq,
    show qBinomial (Complex.exp p) d (n-j) = qBinomial (Complex.exp p) (n-j) d by
      simp [qBinomial,add_comm,mul_comm], qBinomial_eq_prod hq]
  simp only [axisLogComplex,axisNumeratorAt,Complex.exp_sub,Complex.exp_sum,← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  have hp₀ : (p*((n:ℂ)+i+1-(j:ℝ)-0)) = ((n-j+i+1:ℕ):ℂ)*p := by
    push_cast [Nat.cast_sub hj]
    ring
  have hp₁ : p*((0:ℕ)+i+1-(0:ℝ)-0 : ℂ) = ((i+1:ℕ):ℂ)*p := by
    push_cast
    ring
  rw [hp₀,hp₁,Complex.exp_nat_mul,Complex.exp_nat_mul,
    Complex.exp_log (sub_ne_zero.mpr (hq (n-j+i)).symm),
    Complex.exp_log (sub_ne_zero.mpr (hq i).symm)]

/-- The entire complex count disk is bounded by a real geometric
envelope on the atom radii. -/
theorem numeratorAtom_norm_le (p : ℂ) (n i : ℕ) (s R : ℝ) (u : ℂ) (hu : ‖u‖ ≤ R) :
    ‖Complex.exp (p*((n:ℂ)+i+1-s-u))‖ ≤
      exp (p.re*((n:ℝ)-s+1)+‖p‖*R) * exp p.re^i := by
  rw [Complex.norm_exp,← exp_nat_mul,← exp_add]
  apply exp_le_exp.mpr
  have hs : (p*((n:ℂ)+i+1-s-u)).re = p.re*((n:ℝ)+i+1-s)-(p*u).re := by
    rw [mul_sub,Complex.sub_re]
    rw [show (n:ℂ)+i+1-s = (((n:ℝ)+i+1-s:ℝ):ℂ) by push_cast; rfl]
    simp
  rw [hs]
  have hu' := mul_le_mul_of_nonneg_left hu (norm_nonneg p)
  have hm := (neg_le_abs (p*u).re).trans (Complex.abs_re_le_norm (p*u))
  rw [norm_mul] at hm
  linarith only [hm,hu']

private theorem axisNumeratorAt_holomorphic {p : ℂ} (hp : p.re < 0) {R : ℝ}
    (d n : ℕ) (s : ℝ) (hR : exp (p.re*((n:ℝ)-s+1)+‖p‖*R) ≤ 1/2) :
    DifferentiableOn ℂ (axisNumeratorAt p d n s) (Metric.closedBall 0 R) := by
  intro u hu
  have hu' : ‖u‖ ≤ R := by simpa using hu
  apply DifferentiableAt.differentiableWithinAt
  unfold axisNumeratorAt
  apply DifferentiableAt.fun_sum
  intro i _
  have hnorm := (numeratorAtom_norm_le p n i s R u hu').trans
    (mul_le_of_le_one_right (exp_pos _).le (pow_le_one₀ (exp_pos p.re).le (exp_lt_one_iff.mpr hp).le))
  have hs : 1-Complex.exp (p*((n:ℂ)+i+1-s-u)) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_of_norm_lt_one (z := -Complex.exp (p*((n:ℂ)+i+1-s-u)))
    rw [norm_neg]
    exact (hnorm.trans hR).trans_lt one_half_lt_one
  have hd : DifferentiableAt ℂ (fun u : ℂ => 1-Complex.exp (p*((n:ℂ)+i+1-s-u))) u := by fun_prop
  exact (Complex.differentiableAt_log hs).comp u hd

private theorem axisNumeratorAt_norm_le_sum {p : ℂ} (hp : p.re < 0) {R : ℝ}
    (d n : ℕ) (s : ℝ) (hR : exp (p.re*((n:ℝ)-s+1)+‖p‖*R) ≤ 1/2) {u : ℂ} (hu : ‖u‖ ≤ R) :
    ‖axisNumeratorAt p d n s u‖ ≤
      ((3/2)*exp (p.re*((n:ℝ)-s+1)+‖p‖*R))*∑ i ∈ range d, exp p.re^i := by
  let W := exp (p.re*((n:ℝ)-s+1)+‖p‖*R)
  have hq := exp_lt_one_iff.mpr hp
  unfold axisNumeratorAt
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range d, (3/2)*W*exp p.re^i := by
      apply sum_le_sum
      intro i _
      have hnorm := numeratorAtom_norm_le p n i s R u hu
      have hrad := hnorm.trans ((mul_le_of_le_one_right (exp_pos _).le
        (pow_le_one₀ (exp_pos p.re).le hq.le)).trans hR)
      have hb := Complex.norm_log_one_add_half_le_self
        (z:=-Complex.exp (p*((n:ℂ)+i+1-s-u))) (by rwa [norm_neg])
      rw [← sub_eq_add_neg,norm_neg] at hb
      exact hb.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hnorm (by norm_num : (0:ℝ) ≤ 3/2))
    _ = _ := by rw [mul_sum]

private theorem axisNumeratorAt_norm_le {p : ℂ} (hp : p.re < 0) {R : ℝ}
    (d n : ℕ) (s : ℝ) (hR : exp (p.re*((n:ℝ)-s+1)+‖p‖*R) ≤ 1/2) {u : ℂ} (hu : ‖u‖ ≤ R) :
    ‖axisNumeratorAt p d n s u‖ ≤
      (3/2)*exp (p.re*((n:ℝ)-s+1)+‖p‖*R)/(1-exp p.re) := by
  have hq := exp_lt_one_iff.mpr hp
  refine (axisNumeratorAt_norm_le_sum hp d n s hR hu).trans ?_
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (by
      rw [← tsum_geometric_of_lt_one (exp_pos p.re).le hq]
      exact (summable_geometric_of_lt_one (exp_pos p.re).le hq).sum_le_tsum _
        (fun _ _ => pow_nonneg (exp_pos p.re).le _))
    (mul_nonneg (by norm_num) (exp_pos _).le)

/-- Arbitrary-order complex count Taylor remainder on the actual
Gaussian-binomial numerator, using the extracted Cauchy estimate. -/
theorem axisNumeratorAt_taylor {p : ℂ} (hp : p.re < 0) {R : ℝ} (hR : 0 < R)
    (d n : ℕ) (s : ℝ) (hsmall : exp (p.re*((n:ℝ)-s+1)+‖p‖*R) ≤ 1/2)
    {u : ℂ} (hu : ‖u‖ ≤ R/2) (k : ℕ) :
    ‖axisNumeratorAt p d n s u -
      ∑ i ∈ range (k+1), ((i.factorial:ℂ)⁻¹*iteratedDeriv i (axisNumeratorAt p d n s) 0)*u^i‖ ≤
    (3*exp (p.re*((n:ℝ)-s+1)+‖p‖*R)/(1-exp p.re))*(‖u‖/R)^(k+1) := by
  refine (Foulkes.PaperLib.norm_sub_taylor_sum_le_of_differentiableOn_closedBall
    (M:=(3/2)*exp (p.re*((n:ℝ)-s+1)+‖p‖*R)/(1-exp p.re)) hR
    (axisNumeratorAt_holomorphic hp d n s hsmall) (fun w hw => ?_) hu k).trans_eq ?_
  · exact axisNumeratorAt_norm_le hp d n s hsmall (by simpa using hw.le)
  · ring

/-- The count dependence left after extracting the real saddle tilt. -/
def axisResidual (p : ℂ) (d n : ℕ) (s ξ : ℝ) (u : ℂ) : ℂ :=
  axisNumeratorAt p d n s u-axisNumeratorAt p d n s 0-ξ*u

theorem axisResidual_norm_le {p : ℂ} (hp : p.re < 0) {R : ℝ} (hR : 0 < R)
    (d n : ℕ) (s ξ : ℝ) (hsmall : exp (p.re*((n:ℝ)-s+1)+‖p‖*R) ≤ 1/2)
    {u : ℂ} (hu : ‖u‖ ≤ R/2) :
    ‖axisResidual p d n s ξ u‖ ≤
      (3*exp (p.re*((n:ℝ)-s+1)+‖p‖*R)/(1-exp p.re))*(‖u‖/R)^2 +
        ‖deriv (axisNumeratorAt p d n s) 0-ξ‖*‖u‖ := by
  let F := axisNumeratorAt p d n s
  have h := axisNumeratorAt_taylor hp hR d n s hsmall hu 1
  simp only [show 1+1=2 by decide, sum_range_succ, Nat.factorial_one, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_mul, pow_one, pow_zero, mul_one, iteratedDeriv_zero, iteratedDeriv_one,
    sum_range_zero,zero_add] at h
  have he : axisResidual p d n s ξ u = (F u-(F 0+deriv F 0*u)) + (deriv F 0-ξ)*u := by
    unfold axisResidual F
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add h (norm_mul _ _).le)

private theorem axisResidual_exp_holomorphic {p : ℂ} (hp : p.re < 0) {R S : ℝ}
    (hSR : S ≤ R) (d n : ℕ) (s ξ : ℝ)
    (hsmall : exp (p.re*((n:ℝ)-s+1)+‖p‖*R) ≤ 1/2) :
    DifferentiableOn ℂ (fun u => Complex.exp (axisResidual p d n s ξ u)) (Metric.closedBall 0 S) := by
  have hF := (axisNumeratorAt_holomorphic hp d n s hsmall).mono
    (Metric.closedBall_subset_closedBall hSR)
  have hG : DifferentiableOn ℂ (fun u : ℂ => (ξ:ℂ)*u) (Metric.closedBall 0 S) := by fun_prop
  exact Complex.differentiable_exp.comp_differentiableOn ((hF.sub (differentiableOn_const _)).sub hG)

/-- After removing the count tilt, the exact complex count factor can
be replaced by its Taylor polynomial on a smaller disk. The error
retains the smallness of the first derivative and of the radial tail. -/
theorem exp_axisResidual_taylor {p : ℂ} (hp : p.re < 0) {R S : ℝ} (hR : 0 < R)
    (hS : 0 < S) (hSR : S ≤ R/2) (d n : ℕ) (s ξ : ℝ)
    (hsmall : exp (p.re*((n:ℝ)-s+1)+‖p‖*R) ≤ 1/2)
    {u : ℂ} (hu : ‖u‖ ≤ S/2) (k : ℕ) :
    let F := fun u => Complex.exp (axisResidual p d n s ξ u)
    let B := (3*exp (p.re*((n:ℝ)-s+1)+‖p‖*R)/(1-exp p.re))*(S/R)^2 +
      ‖deriv (axisNumeratorAt p d n s) 0-ξ‖*S
    ‖F u - ∑ i ∈ range (k+1), ((i.factorial:ℂ)⁻¹*iteratedDeriv i F 0)*u^i‖ ≤
      2*exp B*(‖u‖/S)^(k+1) := by
  dsimp only
  apply Foulkes.PaperLib.norm_sub_taylor_sum_le_of_differentiableOn_closedBall hS
    (axisResidual_exp_holomorphic hp (hSR.trans (by linarith)) d n s ξ hsmall) _ hu k
  intro w hw
  have hw' : ‖w‖ = S := by simpa using hw
  rw [Complex.norm_exp]
  apply exp_le_exp.mpr
  exact (Complex.re_le_norm _).trans
    ((axisResidual_norm_le hp hR d n s ξ hsmall (hw'.le.trans hSR)).trans_eq (by rw [hw']))

private theorem axisNumeratorAt_add (p : ℂ) (a b n : ℕ) (s : ℝ) (u : ℂ) :
    axisNumeratorAt p (a+b) n s u =
      axisNumeratorAt p a n s u+axisNumeratorAt p b (n+a) s u := by
  simp only [axisNumeratorAt,sum_range_add,Nat.cast_add,add_assoc]

/-- At complex count and spatial phases the common zero-color factors
still cancel before any Taylor expansion. -/
theorem axisLogComplex_swap (p : ℂ) {a b : ℕ} (hab : a ≤ b) (s : ℝ) (u : ℂ) :
    axisLogComplex p a b s u-axisLogComplex p b a s u =
      axisNumeratorAt p (b-a) a 0 0-axisNumeratorAt p (b-a) a s u := by
  unfold axisLogComplex
  have hsplit (t : ℝ) (w : ℂ) :
      axisNumeratorAt p b 0 t w =
        axisNumeratorAt p a 0 t w + axisNumeratorAt p (b-a) a t w := by
    have h := axisNumeratorAt_add p a (b-a) 0 t w
    simpa only [Nat.add_sub_of_le hab,zero_add] using h
  have htotal := axisNumeratorAt_add p a b 0 s u
  have htotal' := axisNumeratorAt_add p b a 0 s u
  rw [Nat.add_comm b a] at htotal'
  simp only [zero_add] at htotal htotal'
  linear_combination hsplit 0 0 - hsplit s u + htotal - htotal'

/-- Holomorphic disk bound for the zero-color insertion after its
common factors cancel. -/
theorem axisLogComplex_swap_disk_bound {p : ℂ} (hp : p.re < 0) {R : ℝ} (hR : 0 ≤ R)
    {a b : ℕ} (hab : a ≤ b) {s : ℝ} (hs : 0 ≤ s)
    (hsmall : exp (p.re*((a:ℝ)-s+1)+‖p‖*R) ≤ 1/2) :
    let F := fun u => axisLogComplex p a b s u-axisLogComplex p b a s u
    DifferentiableOn ℂ F (Metric.closedBall 0 R) ∧
    ∀ u ∈ Metric.closedBall (0:ℂ) R, ‖F u‖ ≤
      (3*exp (p.re*((a:ℝ)-s+1)+‖p‖*R)) * (∑ i ∈ range (b-a), exp p.re^i) := by
  let W := exp (p.re*((a:ℝ)-s+1)+‖p‖*R)
  let G := ∑ i ∈ range (b-a), exp p.re^i
  have hW : exp (p.re*((a:ℝ)-0+1)+‖p‖*0) ≤ W := by
    apply exp_le_exp.mpr
    have h₀ := mul_nonneg_of_nonpos_of_nonpos hp.le (neg_nonpos.mpr hs)
    have h₁ := mul_nonneg (norm_nonneg p) hR
    linarith only [h₀,h₁]
  simp_rw [axisLogComplex_swap p hab s]
  refine ⟨(differentiableOn_const _).sub (axisNumeratorAt_holomorphic hp (b-a) a s hsmall),?_⟩
  intro w hw
  have hw' : ‖w‖ ≤ R := by simpa using hw
  have h₀ := axisNumeratorAt_norm_le_sum hp (b-a) a 0 (hW.trans hsmall) (by simp : ‖(0:ℂ)‖ ≤ 0)
  have h₁ := axisNumeratorAt_norm_le_sum hp (b-a) a s hsmall hw'
  have hG : 0 ≤ G := sum_nonneg fun i _ => pow_nonneg (exp_pos _).le _
  exact (norm_sub_le _ _).trans
    ((add_le_add (h₀.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hW (by norm_num)) hG)) h₁).trans_eq (by ring))

/-- Taylor bound for the zero-color insertion after its common factors
cancel. The finite width-gap sum preserves the scale of the insertion. -/
theorem axisLogComplex_swap_taylor {p : ℂ} (hp : p.re < 0) {R : ℝ} (hR : 0 < R)
    {a b : ℕ} (hab : a ≤ b) {s : ℝ} (hs : 0 ≤ s)
    (hsmall : exp (p.re*((a:ℝ)-s+1)+‖p‖*R) ≤ 1/2)
    {u : ℂ} (hu : ‖u‖ ≤ R/2) (k : ℕ) :
    let F := fun u => axisLogComplex p a b s u-axisLogComplex p b a s u
    ‖F u - ∑ i ∈ range (k+1), ((i.factorial:ℂ)⁻¹*iteratedDeriv i F 0)*u^i‖ ≤
      (6*exp (p.re*((a:ℝ)-s+1)+‖p‖*R)) *
        (∑ i ∈ range (b-a), exp p.re^i) * (‖u‖/R)^(k+1) := by
  obtain ⟨hF,hB⟩ := axisLogComplex_swap_disk_bound hp hR.le hab hs hsmall
  exact (Foulkes.PaperLib.norm_sub_taylor_sum_le_of_differentiableOn_closedBall
    hR hF (fun w hw => hB w (Metric.sphere_subset_closedBall hw)) hu k).trans_eq (by ring)

/-- The first count Taylor coefficient is an exact sum of logarithmic
derivatives of the numerator atoms. -/
theorem axisNumeratorAt_hasDerivAt_zero {p : ℂ} (hp : p.re < 0) (d n : ℕ)
    {s : ℝ} (hs : s < (n:ℝ)+1) :
    HasDerivAt (axisNumeratorAt p d n s)
      (∑ i ∈ range d, p*Complex.exp (p*((n:ℂ)+i+1-s))/(1-Complex.exp (p*((n:ℂ)+i+1-s)))) 0 := by
  unfold axisNumeratorAt
  apply HasDerivAt.fun_sum
  intro i _
  let c : ℂ := (n:ℂ)+i+1-s
  have hc : c = (((n:ℝ)+i+1-s:ℝ):ℂ) := by unfold c; push_cast; rfl
  have hnorm : ‖Complex.exp (p*c)‖ < 1 := by
    rw [hc,Complex.norm_exp]
    apply exp_lt_one_iff.mpr
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_neg_of_neg_of_pos hp (by linarith [Nat.cast_nonneg (α:=ℝ) i])
  have hparam : HasDerivAt (fun w : ℂ => p*(c-w)) (-p) 0 := by
    simpa only [id_eq,mul_neg,mul_one] using
      HasDerivAt.const_mul p (HasDerivAt.const_sub c (hasDerivAt_id (0:ℂ)))
  have hArg := HasDerivAt.const_sub 1 hparam.cexp
  have hslit : (fun w : ℂ => 1-Complex.exp (p*(c-w))) 0 ∈ Complex.slitPlane := by
    have h := Complex.mem_slitPlane_of_norm_lt_one (z:=-Complex.exp (p*c))
      ((norm_neg _).trans_lt hnorm)
    simpa only [sub_zero,← sub_eq_add_neg] using h
  have h := hArg.clog hslit
  change HasDerivAt (fun w : ℂ => Complex.log (1-Complex.exp (p*(c-w)))) _ 0
  convert h using 1
  simp only [sub_zero]
  ring

/-- The first complex Taylor coefficient at real radii agrees with the
real count equation. Consequently the real saddle tilt cancels it exactly. -/
theorem axisNumeratorAt_deriv_real {v : ℝ} (hv : v < 0) (d n : ℕ)
    {s : ℝ} (hs : s < (n:ℝ)+1) :
    deriv (axisNumeratorAt (v:ℂ) d n s) 0 = (axisCountDeriv v d n s:ℂ) := by
  rw [(axisNumeratorAt_hasDerivAt_zero (by simpa using hv) d n hs).deriv]
  unfold axisCountDeriv binaryDensity
  rw [mul_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  push_cast
  rw [mul_div_assoc',show (n:ℂ)+i+1-s=(n:ℂ)+i-s+1 by ring]

end
end Foulkes.FixedScale.Transition
