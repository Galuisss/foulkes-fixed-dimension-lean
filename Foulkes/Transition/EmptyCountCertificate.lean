import Foulkes.FixedScale.Transition
import Foulkes.Transition.CurveInsertion

namespace Foulkes.FixedScale.Transition

open Real Set
noncomputable section

/-- A relative asymptotic for the actual inserted derivative gives the
exact positive prefactor required by the empty-count comparison. -/
theorem emptyCount_of_relative_derivative {r : ℕ} (x : Configuration r) (J : ℕ) (hJ : J ≤ x.a)
    (S A B P : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hinsert : ∀ t ∈ Icc (0:ℝ) 1, B t+δ ≤ A t)
    (hP : ∀ t ∈ Icc (0:ℝ) 1, 2*δ ≤ P t)
    (hstat : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt S (-(A t-B t)) t)
    (herr : ∀ t ∈ Icc (0:ℝ) 1,
      |deriv (CountCurve.curve x J) t + P t*exp (S t)*(A t-B t)| ≤
        (P t*exp (S t)*(A t-B t))/2)
    (hleft : |CountCurve.remainder x x.b x.a J| ≤ δ^2/8*exp (S 0))
    (hright : |CountCurve.remainder x x.a x.b J| ≤ δ^2/8*exp (S 1)) :
    Nonempty (EmptyCount x) := by
  let p (t : ℝ) := -deriv (CountCurve.curve x J) t/(exp (S t)*(A t-B t))
  have hgap (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < A t-B t := by
    linarith only [hδ,hinsert t ht]
  refine ⟨⟨J,hJ,S,A,B,p,δ,hδ,hδ',hinsert,?_,hstat,?_,hleft,hright⟩⟩
  · intro t ht
    have hd := (abs_le.mp (herr t ht)).2
    have hp : δ ≤ P t/2 := by linarith only [hP t ht]
    have hpos := mul_pos (exp_pos (S t)) (hgap t ht)
    have he := mul_le_mul_of_nonneg_right hp hpos.le
    change δ ≤ -deriv (CountCurve.curve x J) t/(exp (S t)*(A t-B t))
    rw [le_div_iff₀ hpos]
    linarith only [hd,he]
  · intro t ht
    have he := div_mul_cancel₀ (-deriv (CountCurve.curve x J) t)
      (mul_pos (exp_pos (S t)) (hgap t ht)).ne'
    have hd : deriv (CountCurve.curve x J) t = -(p t*exp (S t)*(A t-B t)) := by
      change deriv (CountCurve.curve x J) t = -((-(deriv (CountCurve.curve x J) t) /
        (exp (S t)*(A t-B t)))*exp (S t)*(A t-B t))
      rw [mul_assoc,he,neg_neg]
    exact (CountCurve.hasDerivAt_curve_insertions x J t).differentiableAt.hasDerivAt.congr_deriv hd

end
end Foulkes.FixedScale.Transition
