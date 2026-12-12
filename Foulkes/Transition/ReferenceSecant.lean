import Foulkes.FixedScale.Spatial.Marginal
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Foulkes.FixedScale.Transition

open Finset Real Set Spatial
open scoped BigOperators
noncomputable section

/-- Between two strictly negative real logarithms the density difference
is the displacement times a curvature between the endpoint curvatures. -/
theorem exists_binaryCurvature_secant {a b : ℝ} (ha : a < 0) (hb : b < 0) :
    ∃ q, min a b ≤ q ∧ q ≤ max a b ∧
      binaryDensity b-binaryDensity a = binaryCurvature q*(b-a) := by
  have step {u v : ℝ} (huv : u < v) (hv : v < 0) :
      ∃ q ∈ Set.Ioo u v, binaryDensity v-binaryDensity u = binaryCurvature q*(v-u) := by
    have hc : ContinuousOn binaryDensity (Set.Icc u v) := fun q hq =>
      (hasDerivAt_binaryDensity (hq.2.trans_lt hv)).continuousAt.continuousWithinAt
    obtain ⟨q,hq,he⟩ := exists_deriv_eq_slope binaryDensity huv hc fun q hq =>
      (hasDerivAt_binaryDensity (hq.2.trans hv)).differentiableAt.differentiableWithinAt
    have hm := (hasDerivAt_binaryDensity (hq.2.trans hv)).deriv
    rw [hm,eq_div_iff (sub_ne_zero.mpr huv.ne')] at he
    exact ⟨q,hq,he.symm⟩
  rcases lt_trichotomy a b with hab|hab|hab
  · obtain ⟨q,hq,he⟩ := step hab hb
    exact ⟨q,(min_le_left _ _).trans hq.1.le,hq.2.le.trans (le_max_right _ _),he⟩
  · subst b
    exact ⟨a,by simp,by simp,by simp⟩
  · obtain ⟨q,hq,he⟩ := step hab ha
    refine ⟨q,(min_le_right _ _).trans hq.1.le,hq.2.le.trans (le_max_left _ _),?_⟩
    linarith only [he]

/-- Curvature is monotone throughout the real domain of convergence. -/
theorem binaryCurvature_mono {a b : ℝ} (hab : a ≤ b) (hb : b < 0) :
    binaryCurvature a ≤ binaryCurvature b := by
  have hp : 0 < 1-exp b := sub_pos.mpr (exp_lt_one_iff.mpr hb)
  exact div_le_div₀ (exp_pos _).le (exp_le_exp.mpr hab) (sq_pos_of_pos hp)
    (pow_le_pow_left₀ hp.le (sub_le_sub_left (exp_le_exp.mpr hab) 1) 2)

/-- The mixed covariance entries have a rowwise bound even when the
other row has a much larger reference load. -/
theorem coordinate_crossCovariance {k d : ℕ} {u : ℝ} {v : Fin k → ℝ} {S : Finset (Spatial.Atom k d)}
    (hs : NonemptyParts S) (hu : u ≤ 0) (hv : ∀ i, v i < 0) (i j : Fin k)
    {c : Spatial.Atom k d → ℝ} (hc : ∀ α ∈ S, c α ≤ binaryCurvature (logAt α u (inflate v))) :
    ∑ α ∈ S, c α*coordinate v α i*coordinate v α j ≤ 4*(momentCost k^2*amount v i) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (coordinate_sum (S:=S) hu hv i) (by norm_num))
  rw [mul_sum]
  apply sum_le_sum
  intro α hα
  let a := logAt α u v
  let D := distance v α
  have ha : a < 0 := logAt_neg hu hv (hs _ hα)
  have hd : D ≤ -a := distance_le hu v α
  have hc' := hc α hα
  rw [log_inflate] at hc'
  have hb : 0 ≤ binaryCurvature (a+D/2) := by unfold binaryCurvature; positivity
  have hfirst := mul_le_mul hc' (coordinate_le hv α j) (coordinate_pos hv α j) hb
  have hsecond := (curvature_absorb ha (distance_nonneg hv α) hd).trans
    (mul_le_mul_of_nonneg_left (Color.density_le (twice_inflate u v α)
      (logAt_neg hu (inflate_neg (inflate_neg hv)) (hs _ hα))) (by norm_num))
  have ht := mul_le_mul_of_nonneg_right (hfirst.trans ((le_of_eq (mul_comm _ _)).trans hsecond))
    (coordinate_pos hv α i)
  linarith only [ht]

end
end Foulkes.FixedScale.Transition
