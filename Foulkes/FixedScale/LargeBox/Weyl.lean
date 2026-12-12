import Foulkes.FixedScale.LargeBox.Centered

namespace Foulkes.FixedScale.LargeBox.Saddle
open Finset Real MeasureTheory Filter Topology
noncomputable section
variable {r n d : ℕ} {x : Configuration r} (z : Saddle x n d) {A : ℝ}

def gap (i j : Fin (r+3)) := exp (z.v i) - exp (z.v j)

theorem gap_pos (h : z.Regular A) {i j : Fin (r+3)} (hij : i < j) : 0 < z.gap i j :=
  sub_pos.mpr (exp_lt_exp.mpr (z.v_strict h hij))

def leading := ∏ i : Fin (r+3), ∏ j ∈ Ioi i, z.gap i j

theorem leading_pos (h : z.Regular A) : 0 < z.leading :=
  prod_pos fun _ _ => prod_pos fun _ hj => z.gap_pos h (mem_Ioi.mp hj)

def chord (t : ℝ) := Complex.exp (Complex.I*t)

@[simp] theorem chord_zero : chord 0 = 1 := by simp [chord]
@[simp] theorem norm_chord (t : ℝ) : ‖chord t‖ = 1 := by simp [chord,Complex.norm_exp]

theorem chord_bound (t : ℝ) : ‖chord t-1‖ ≤ 2*|t| := by
  have h := exp_error (L:=1) (norm_chord t).le (b:=0) (by simp)
  simpa [chord] using h

def pair (v : Phases r) (i j : Fin (r+3)) :=
  ((exp (z.v i):ℂ) * chord (spatialPhase v i) -
   (exp (z.v j):ℂ) * chord (spatialPhase v j)) / z.gap i j

def phaseError (v : Phases r) :=
  (∏ i : Fin (r+3), ∏ j ∈ Ioi i, z.pair v i j) * chord (adjustment x (spatialPhase v))

theorem phaseError_eq (v : Phases r) : z.phaseError v =
    z.weyl (spatialPhase v) / (z.leading:ℂ) * chord (adjustment x (spatialPhase v)) := by
  simp only [phaseError,pair,prod_div_distrib,leading,Complex.ofReal_prod]
  rfl

theorem centered_relative (h : z.Regular A) (v : Phases r) :
    z.centered v = (z.leading:ℂ) *
      (Complex.exp (z.centeredLog (v 0) (spatialPhase v)) * z.phaseError v) := by
  rw [z.phaseError_eq,centered,chord]
  have hn : (z.leading:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (z.leading_pos h).ne'
  field_simp

def phaseStep (i : Fin (r+3)) : ℝ :=
  spatialPhase (fun j => (z.sizes j)⁻¹) i

theorem phaseStep_nonneg (i) : 0 ≤ z.phaseStep i := by
  cases i using Fin.cases with
  | zero => exact le_rfl
  | succ i => exact (inv_pos.mpr (z.sizes_pos i.succ)).le

theorem spatial_eval (v : Phases r) (i : Fin (r+3)) :
    spatialPhase (z.scale v) i = v i*z.phaseStep i := by
  cases i using Fin.cases with
  | zero => simp [phaseStep,spatialPhase]
  | succ i => exact (z.scale_eval _ _).trans (div_eq_mul_inv _ _)

theorem spatial_le (v : Phases r) (i : Fin (r+3)) :
    |spatialPhase (z.scale v) i| ≤ ‖v‖*z.phaseStep i := by
  rw [z.spatial_eval,abs_mul,abs_of_nonneg (z.phaseStep_nonneg _)]
  exact mul_le_mul_of_nonneg_right (by simpa using norm_le_pi_norm v i) (z.phaseStep_nonneg _)

def variation (i j : Fin (r+3)) :=
  2 * (exp (z.v i)*z.phaseStep i + exp (z.v j)*z.phaseStep j) / z.gap i j

theorem variation_nonneg (h : z.Regular A) {i j} (hij : i < j) : 0 ≤ z.variation i j :=
  div_nonneg (mul_nonneg (by norm_num) (add_nonneg
    (mul_nonneg (exp_pos _).le (z.phaseStep_nonneg _))
    (mul_nonneg (exp_pos _).le (z.phaseStep_nonneg _)))) (z.gap_pos h hij).le

theorem pair_bound (h : z.Regular A) (v : Phases r) {i j} (hij : i < j) :
    ‖z.pair (z.scale v) i j - 1‖ ≤ ‖v‖*z.variation i j := by
  let a (i : Fin (r+3)) := (exp (z.v i):ℂ)*(chord (spatialPhase (z.scale v) i)-1)
  have ha (i) : ‖a i‖ ≤ exp (z.v i)*(2*(‖v‖*z.phaseStep i)) := by
    unfold a
    rw [
      norm_mul,Complex.norm_real,norm_eq_abs,abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((chord_bound _).trans
      (mul_le_mul_of_nonneg_left (z.spatial_le v i) (by norm_num))) (exp_pos _).le
  have hg := z.gap_pos h hij
  have he : z.pair (z.scale v) i j - 1 = (a i-a j) / z.gap i j := by
    rw [pair,div_sub_one (Complex.ofReal_ne_zero.mpr hg.ne')]
    congr 1
    simp only [a,gap,Complex.ofReal_sub]; ring
  rw [he,norm_div,Complex.norm_real,norm_eq_abs,abs_of_pos hg,variation,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hg.le
  linarith only [norm_sub_le (a i) (a j),ha i,ha j]

end
end Foulkes.FixedScale.LargeBox.Saddle
