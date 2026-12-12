import Foulkes.Transition.CurveMomentBound
import Foulkes.Transition.EmptyCenter.Basic

namespace Foulkes.FixedScale.Transition.EmptyMoments

open Finset Filter Topology Real EmptyCenter
open scoped Classical

noncomputable section

variable {r : ℕ}

def radii (p : Fin (r+2) → ℂ) := fun i ↦ Complex.exp (p i)

def pressure (q : Configuration r) (t : ℝ) (ξ : ℂ) (p : Fin (r+2) → ℂ) : ℂ :=
  complexMixedColorPressure q t (radii p) (Complex.exp ξ)

def mean (q : Configuration r) (t : ℝ) (ξ : ℂ) (p : Fin (r+2) → ℂ) : ℂ :=
  (1-(t:ℂ))*complexPositiveCountMean q.a (radii p) (Complex.exp ξ) +
    (t:ℂ)*complexPositiveCountMean q.b (radii p) (Complex.exp ξ)

def center (q : Configuration r) (t : ℝ) (s ξ : ℂ) (p : Fin (r+2) → ℂ) (w : ℂ) : ℂ :=
  pressure q t (ξ+w) p-pressure q t ξ p-s*w

def shell (q : Configuration r) (ξ : ℂ) (p : Fin (r+2) → ℂ) : ℂ :=
  complexPositiveCountPressure q.b (radii p) (Complex.exp ξ)-
    complexPositiveCountPressure q.a (radii p) (Complex.exp ξ)

def diskAdmissible (d : ℕ) (p : Fin (r+2) → ℂ) (ξ : ℂ) (R : ℝ) : Prop :=
  ∀ i : PositiveAlphabet r d, ‖Complex.exp ξ*positiveWeight (radii p) i‖*exp R < 1

def diskVariance (q : Configuration r) (t : ℝ) (p : Fin (r+2) → ℂ) (ξ : ℂ) (R : ℝ) : ℝ :=
  (1-t)*countDiskVariance q.a (radii p) (Complex.exp ξ) R +
    t*countDiskVariance q.b (radii p) (Complex.exp ξ) R

private theorem positive_pressure_differentiableOn (d : ℕ) (p : Fin (r+2) → ℂ) (ξ : ℂ) (R : ℝ)
    (h : diskAdmissible d p ξ R) :
    DifferentiableOn ℂ (fun w ↦ complexPositiveCountPressure d (radii p) (Complex.exp (ξ+w)))
      (Metric.closedBall 0 R) := by
  intro w hw
  simp only [Complex.exp_add]
  apply (complexPositiveCountPressure_hasDerivAt_logShift _ _ _ ?_).differentiableAt.differentiableWithinAt
  intro i
  rw [mul_right_comm (Complex.exp ξ),norm_mul]
  have hR : ‖w‖ ≤ R := by simpa using hw
  exact (mul_le_mul_of_nonneg_left ((Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr hR))
    (norm_nonneg _)).trans_lt (h i)

theorem center_differentiableOn (q : Configuration r) (t : ℝ) (s ξ : ℂ) (p : Fin (r+2) → ℂ) (R : ℝ)
    (ha : diskAdmissible q.a p ξ R) (hb : diskAdmissible q.b p ξ R) :
    DifferentiableOn ℂ (center q t s ξ p) (Metric.closedBall 0 R) := by
  unfold center pressure complexMixedColorPressure
  exact (((positive_pressure_differentiableOn _ _ _ _ ha).const_mul _).add
    ((positive_pressure_differentiableOn _ _ _ _ hb).const_mul _)).sub
    (differentiableOn_const _) |>.sub (differentiableOn_id.const_mul _)

theorem shell_shift_differentiableOn (q : Configuration r) (p : Fin (r+2) → ℂ) (ξ : ℂ) (R : ℝ)
    (ha : diskAdmissible q.a p ξ R) (hb : diskAdmissible q.b p ξ R) :
    DifferentiableOn ℂ (fun w ↦ shell q (ξ+w) p) (Metric.closedBall 0 R) :=
  (positive_pressure_differentiableOn _ _ _ _ hb).sub (positive_pressure_differentiableOn _ _ _ _ ha)

theorem norm_center_le (q : Configuration r) (t : ℝ) (s ξ : ℂ) (p : Fin (r+2) → ℂ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) {R : ℝ} (hR : 0 ≤ R)
    (ha : diskAdmissible q.a p ξ R) (hb : diskAdmissible q.b p ξ R)
    {w : ℂ} (hw : ‖w‖ ≤ R) :
    ‖center q t s ξ p w‖ ≤ ‖mean q t ξ p-s‖*‖w‖ + diskVariance q t p ξ R*‖w‖^2 := by
  let z := Complex.exp ξ
  let y := radii p
  let F (d : ℕ) := complexPositiveCountPressure d y (z*Complex.exp w)-complexPositiveCountPressure d y z -
    complexPositiveCountMean d y z*w
  have hF (d : ℕ) (hd : diskAdmissible d p ξ R) : ‖F d‖ ≤ countDiskVariance d y z R*‖w‖^2 :=
    norm_complexPositiveCountPressure_sub_linear_le y z hR hd hw
  have he : center q t s ξ p w = (mean q t ξ p-s)*w+((1-(t:ℂ))*F q.a+(t:ℂ)*F q.b) := by
    unfold center mean pressure complexMixedColorPressure F z y
    rw [Complex.exp_add]
    ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le ((norm_add_le _ _).trans ?_))
  simp only [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht'),abs_of_nonneg ht]
  rw [diskVariance,add_mul,mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (hF _ ha) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (hF _ hb) ht)

/-- The center may be complex. The count derivative bound pays the
phase displacement of the mean and the absolute radial variance. -/
theorem norm_iteratedDeriv_cexp_center_mul_le (q : Configuration r) (t : ℝ) (s ξ : ℂ)
    (p : Fin (r+2) → ℂ) (ht : 0 ≤ t) (ht' : t ≤ 1) {R M D₀ : ℝ} (hR : 0 < R)
    (ha : diskAdmissible q.a p ξ R) (hb : diskAdmissible q.b p ξ R)
    (hM : ‖mean q t ξ p-s‖*R + diskVariance q t p ξ R*R^2 ≤ M)
    (D : ℂ → ℂ) (hd : DifferentiableOn ℂ D (Metric.closedBall 0 R))
    (hD : ∀ w ∈ Metric.sphere (0:ℂ) R, ‖D w‖ ≤ D₀) (k : ℕ) :
    ‖iteratedDeriv k (fun w ↦ Complex.exp (center q t s ξ p w)*D w) 0‖ ≤
      (k.factorial:ℝ)*(exp M*D₀)/R^k := by
  refine Foulkes.FixedScale.Transition.norm_iteratedDeriv_le_of_disk_bound hR ((center_differentiableOn q t s ξ p R ha hb).cexp.mul hd)
    (fun w hw ↦ ?_) k
  have he : ‖w‖ = R := by simpa using hw
  have hh := norm_center_le q t s ξ p ht ht' hR.le ha hb he.le
  rw [he] at hh
  change ‖Complex.exp (center q t s ξ p w)*D w‖ ≤ exp M*D₀
  rw [norm_mul]
  exact mul_le_mul ((Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr (hh.trans hM)))
    (hD w hw) (norm_nonneg _) (exp_pos _).le

theorem norm_iteratedDeriv_cexp_center_le (q : Configuration r) (t : ℝ) (s ξ : ℂ)
    (p : Fin (r+2) → ℂ) (ht : 0 ≤ t) (ht' : t ≤ 1) {R M : ℝ} (hR : 0 < R)
    (ha : diskAdmissible q.a p ξ R) (hb : diskAdmissible q.b p ξ R)
    (hM : ‖mean q t ξ p-s‖*R + diskVariance q t p ξ R*R^2 ≤ M) (k : ℕ) :
    ‖iteratedDeriv k (fun w ↦ Complex.exp (center q t s ξ p w)) 0‖ ≤ (k.factorial:ℝ)*exp M/R^k := by
  simpa only [mul_one] using norm_iteratedDeriv_cexp_center_mul_le q t s ξ p ht ht' hR ha hb hM
    (fun _ ↦ 1) (differentiableOn_const _) (fun _ _ ↦ norm_one.le) k

end
end Foulkes.FixedScale.Transition.EmptyMoments
