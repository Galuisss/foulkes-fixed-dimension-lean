import Foulkes.Transition.EmptyMoments.Cauchy

namespace Foulkes.FixedScale.Transition.EmptyMoments

open Finset Real EmptyCenter Foulkes.Finite
open LargeBox.Saddle (chord chord_bound norm_chord)
open scoped Classical

noncomputable section
variable {r d : ℕ}

theorem norm_positiveWeight_radii (p : Fin (r+2) → ℂ) (a : PositiveAlphabet r d) :
    ‖positiveWeight (radii p) a‖ = positiveWeight (fun i ↦ exp (p i).re) a := by
  simp only [positiveWeight,radii,norm_prod,norm_pow,Complex.norm_exp]

theorem norm_atom_log_eq (p : Fin (r+2) → ℂ) (ξ : ℂ) (a : PositiveAlphabet r d) :
    ‖Complex.exp ξ*positiveWeight (radii p) a‖ =
      exp ξ.re*positiveWeight (fun i ↦ exp (p i).re) a := by
  rw [norm_mul,Complex.norm_exp,norm_positiveWeight_radii]

theorem positiveWeight_move (p : Fin (r+2) → ℂ) (φ : Fin (r+2) → ℝ) (a : PositiveAlphabet r d) :
    positiveWeight (radii (move p φ)) a = positiveWeight (radii p) a*chord (positiveSpatialLog a φ) := by
  unfold positiveWeight
  simp only [radii,move,Complex.exp_add,mul_pow,prod_mul_distrib]
  congr 1
  simp only [phase,chord,← Complex.exp_nat_mul,← Complex.exp_sum,positiveSpatialLog_apply,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ ↦ by ring

theorem diskAdmissible_move_iff (d : ℕ) (p : Fin (r+2) → ℂ) (φ : Fin (r+2) → ℝ) (ξ : ℂ) (R : ℝ) :
    diskAdmissible d (move p φ) ξ R ↔ diskAdmissible d p ξ R := by
  simp only [diskAdmissible,positiveWeight_move,norm_mul,norm_chord,mul_one]

theorem diskVariance_move (q : Configuration r) (t : ℝ) (p : Fin (r+2) → ℂ)
    (φ : Fin (r+2) → ℝ) (ξ : ℂ) (R : ℝ) :
    diskVariance q t (move p φ) ξ R = diskVariance q t p ξ R := by
  simp only [diskVariance,countDiskVariance,positiveWeight_move,norm_mul,norm_chord,mul_one]

private theorem density_phase_bound {z : ℂ} (φ : ℝ) {δ : ℝ} (hδ : 0 < δ) (hz : ‖z‖ ≤ 1-δ) :
    ‖z*chord φ/(1-z*chord φ)-z/(1-z)‖ ≤ (2/δ^2)*‖z‖*|φ| := by
  have h₁ : δ ≤ ‖1-z‖ := by
    have h := norm_sub_norm_le (1:ℂ) z
    rw [norm_one] at h
    linarith only [h,hz]
  have h₂ : δ ≤ ‖1-z*chord φ‖ := by
    have h := norm_sub_norm_le (1:ℂ) (z*chord φ)
    simp only [norm_one,norm_mul,norm_chord,mul_one] at h
    linarith only [h,hz]
  have hN₁ : 1-z ≠ 0 := norm_pos_iff.mp (hδ.trans_le h₁)
  have hN₂ : 1-z*chord φ ≠ 0 := norm_pos_iff.mp (hδ.trans_le h₂)
  have he : z*chord φ/(1-z*chord φ)-z/(1-z) = z*(chord φ-1)/((1-z)*(1-z*chord φ)) := by
    field_simp [hN₁,hN₂]
    ring
  rw [he,norm_div,norm_mul,norm_mul]
  have ht := mul_le_mul h₁ h₂ hδ.le ((hδ.trans_le h₁).le)
  rw [← pow_two] at ht
  exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (chord_bound φ) (norm_nonneg _))
    (sq_pos_of_pos hδ) ht).trans_eq (by ring)

/-- The phase displacement of the complex first count moment. Every
spatial derivative retains the exponent of its own letter. -/
theorem norm_positiveMean_move_sub_le (d : ℕ) (p : Fin (r+2) → ℂ) (ξ : ℂ)
    (φ : Fin (r+2) → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hPole : ∀ a : PositiveAlphabet r d, ‖Complex.exp ξ*positiveWeight (radii p) a‖ ≤ 1-δ) :
    ‖complexPositiveCountMean d (radii (move p φ)) (Complex.exp ξ)-
      complexPositiveCountMean d (radii p) (Complex.exp ξ)‖ ≤
      (2/δ^2)*∑ i, |φ i| * ∑ a : PositiveAlphabet r d, (a.val.2.val i:ℝ)*
        ‖Complex.exp ξ*positiveWeight (radii p) a‖ := by
  let z (a : PositiveAlphabet r d) := Complex.exp ξ*positiveWeight (radii p) a
  unfold complexPositiveCountMean
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  simp only [positiveWeight_move,← mul_assoc]
  refine (sum_le_sum (fun a _ ↦ density_phase_bound (positiveSpatialLog a φ) hδ (hPole a))).trans ?_
  calc
    _ ≤ ∑ a : PositiveAlphabet r d, (2/δ^2)*‖z a‖*(∑ i, (a.val.2.val i:ℝ)*|φ i|) := by
      refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [positiveSpatialLog_apply]
      exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ ↦ by
        rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)])
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro a _
      unfold z
      ring

/-- A complex stationary count at the unphased logarithms removes the
entire first moment except for its spatial phase displacement. -/
theorem norm_mean_move_sub_le (q : Configuration r) (t : ℝ) (p : Fin (r+2) → ℂ) (ξ s : ℂ)
    (φ : Fin (r+2) → ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hStat : mean q t ξ p = s)
    (ha : ∀ a : PositiveAlphabet r q.a, ‖Complex.exp ξ*positiveWeight (radii p) a‖ ≤ 1-δ)
    (hb : ∀ a : PositiveAlphabet r q.b, ‖Complex.exp ξ*positiveWeight (radii p) a‖ ≤ 1-δ)
    (U : Fin (r+2) → ℝ)
    (hA : ∀ i, (∑ a : PositiveAlphabet r q.a, (a.val.2.val i:ℝ)*‖Complex.exp ξ*positiveWeight (radii p) a‖) ≤ U i)
    (hB : ∀ i, (∑ a : PositiveAlphabet r q.b, (a.val.2.val i:ℝ)*‖Complex.exp ξ*positiveWeight (radii p) a‖) ≤ U i) :
    ‖mean q t ξ (move p φ)-s‖ ≤ (2/δ^2)*∑ i, |φ i| *U i := by
  rw [← hStat]
  unfold mean
  rw [add_sub_add_comm,← mul_sub,← mul_sub]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr ht'),abs_of_nonneg ht]
  have hBound {d : ℕ} (hP : ∀ a : PositiveAlphabet r d, ‖Complex.exp ξ*positiveWeight (radii p) a‖ ≤ 1-δ)
      (hU : ∀ i, (∑ a : PositiveAlphabet r d, (a.val.2.val i:ℝ)*‖Complex.exp ξ*positiveWeight (radii p) a‖) ≤ U i) :
      ‖complexPositiveCountMean d (radii (move p φ)) (Complex.exp ξ)-
        complexPositiveCountMean d (radii p) (Complex.exp ξ)‖ ≤ (2/δ^2)*∑ i, |φ i| *U i :=
    (norm_positiveMean_move_sub_le d p ξ φ hδ hP).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hU i) (abs_nonneg _)) (by positivity))
  exact (add_le_add (mul_le_mul_of_nonneg_left (hBound ha hA) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (hBound hb hB) ht)).trans_eq (by ring)

end
end Foulkes.FixedScale.Transition.EmptyMoments
