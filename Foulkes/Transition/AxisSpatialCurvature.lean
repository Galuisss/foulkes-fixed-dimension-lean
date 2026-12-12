import Foulkes.Transition.CountElimination
import Foulkes.FixedScale.BinaryVariance

namespace Foulkes.FixedScale.Transition

open Finset Real
open scoped BigOperators
noncomputable section

/-- The spatial second derivative of the real zero-color logarithm,
with its denominator and numerator contributions. -/
def axisSpatialCurvature (d n : ℕ) (v s : ℝ) : ℝ :=
  ∑ i ∈ range d, (((i:ℝ)+1)^2*binaryCurvature (v*((i:ℝ)+1)) -
    ((n:ℝ)+i-s+1)^2*binaryCurvature (v*((n:ℝ)+i-s+1)))

private theorem binaryJ_eq_axisAtomCurvature {v q : ℝ} (hv : v < 0) (hq : 0 < q) :
    binaryJ (-v) q = q^2*binaryCurvature (v*q) := by
  have h := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hv hq)
  have hden : exp (v*q)-1 ≠ 0 := sub_ne_zero.mpr h.ne
  have hden' : 1-exp (v*q) ≠ 0 := sub_ne_zero.mpr h.ne.symm
  rw [binaryJ,binaryCurvature,neg_mul,exp_neg]
  field_simp [Real.exp_ne_zero,hden,hden']

/-- The zero-color axis pressure is spatially convex at real interior
counts. This uses the same declining Hessian kernel as the binary
Gaussian step. -/
theorem axisSpatialCurvature_nonneg {v : ℝ} (hv : v < 0) (d n : ℕ) {s : ℝ} (hs : s ≤ n) :
    0 ≤ axisSpatialCurvature d n v s := by
  unfold axisSpatialCurvature
  apply sum_nonneg
  intro i _
  have h₀ : 0 < (i:ℝ)+1 := by positivity
  have h₁ : (i:ℝ)+1 ≤ (n:ℝ)+i-s+1 := by linarith only [hs]
  rw [← binaryJ_eq_axisAtomCurvature hv h₀,← binaryJ_eq_axisAtomCurvature hv (h₀.trans_le h₁)]
  exact sub_nonneg.mpr ((binaryJ_strictAntiOn (neg_pos.mpr hv)).antitoneOn h₀ (h₀.trans_le h₁) h₁)

theorem axisSpatialLoad_hasDerivAt_spatial {v : ℝ} (hv : v < 0) (d n : ℕ) {s : ℝ}
    (hs : s < (n:ℝ)+1) :
    HasDerivAt (fun w => axisSpatialLoad d n w s) (axisSpatialCurvature d n v s) v := by
  unfold axisSpatialCurvature axisSpatialLoad
  apply HasDerivAt.fun_sum
  intro i _
  let a := (i:ℝ)+1
  let b := (n:ℝ)+i-s+1
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; linarith only [hs,Nat.cast_nonneg (α:=ℝ) i]
  have h (q : ℝ) (hq : 0 < q) :
      HasDerivAt (fun w => q*binaryDensity (w*q)) (q^2*binaryCurvature (v*q)) v := by
    have hd := ((hasDerivAt_binaryDensity (mul_neg_of_neg_of_pos hv hq)).comp v
      ((hasDerivAt_id v).mul_const q)).const_mul q
    refine hd.congr_deriv ?_
    simp only [one_mul]
    ring
  exact (h a ha).fun_sub (h b hb)

/-- The mixed partial contributions to the zero-color count equation
are the same on both sides of the real stationary Hessian. -/
def axisCountSpatialCross (d n : ℕ) (v s : ℝ) : ℝ :=
  ∑ i ∈ range d, binaryDensity (v*((n:ℝ)+i-s+1)) +
    v*∑ i ∈ range d, ((n:ℝ)+i-s+1)*binaryCurvature (v*((n:ℝ)+i-s+1))

private theorem axisNumeratorDensity_along {u : ℝ} {v s : ℝ → ℝ} {dv ds : ℝ}
    (hv : HasDerivAt v dv u) (hs : HasDerivAt s ds u) (hv₀ : v u < 0)
    (n i : ℕ) (hs₀ : s u < (n:ℝ)+1) :
    HasDerivAt (fun z => binaryDensity (v z*((n:ℝ)+i-s z+1)))
      (binaryCurvature (v u*((n:ℝ)+i-s u+1))*(((n:ℝ)+i-s u+1)*dv-v u*ds)) u := by
  have ht : 0 < (n:ℝ)+i-s u+1 := by linarith only [hs₀,Nat.cast_nonneg (α:=ℝ) i]
  have hd := hv.mul ((hs.const_sub ((n:ℝ)+i)).add_const 1)
  have h' : HasDerivAt (fun z => v z*((n:ℝ)+i-s z+1))
      (((n:ℝ)+i-s u+1)*dv-v u*ds) u := hd.congr_deriv (by ring)
  have h := (hasDerivAt_binaryDensity (mul_neg_of_neg_of_pos hv₀ ht)).comp u h'
  exact h

/-- Along simultaneous spatial and count moves, the two partial
derivatives of the zero-color tilt have their exact finite formulas. -/
theorem axisCountDeriv_hasDerivAt_along {u : ℝ} {v s : ℝ → ℝ} {dv ds : ℝ}
    (hv : HasDerivAt v dv u) (hs : HasDerivAt s ds u) (hv₀ : v u < 0)
    (d n : ℕ) (hs₀ : s u < (n:ℝ)+1) :
    HasDerivAt (fun z => axisCountDeriv (v z) d n (s z))
      (dv*axisCountSpatialCross d n (v u) (s u)-ds*axisCenterCurvature d n (v u) (s u)) u := by
  simp only [axisCountDeriv]
  have h := hv.mul (HasDerivAt.fun_sum (u:=range d) (fun i _ =>
    axisNumeratorDensity_along hv hs hv₀ n i hs₀))
  refine h.congr_deriv ?_
  unfold axisCountSpatialCross axisCenterCurvature
  simp only [mul_add,mul_sub,mul_sum,sum_sub_distrib]
  simp only [← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

/-- The spatial gradient changes by the same mixed partial as the
count tilt. -/
theorem axisSpatialLoad_hasDerivAt_along {u : ℝ} {v s : ℝ → ℝ} {dv ds : ℝ}
    (hv : HasDerivAt v dv u) (hs : HasDerivAt s ds u) (hv₀ : v u < 0)
    (d n : ℕ) (hs₀ : s u < (n:ℝ)+1) :
    HasDerivAt (fun z => axisSpatialLoad d n (v z) (s z))
      (dv*axisSpatialCurvature d n (v u) (s u)+ds*axisCountSpatialCross d n (v u) (s u)) u := by
  unfold axisSpatialLoad
  have he (i : ℕ) : HasDerivAt (fun z => ((i:ℝ)+1)*binaryDensity (v z*((i:ℝ)+1)) -
        ((n:ℝ)+i-s z+1)*binaryDensity (v z*((n:ℝ)+i-s z+1)))
      (dv*(((i:ℝ)+1)^2*binaryCurvature (v u*((i:ℝ)+1))-
        ((n:ℝ)+i-s u+1)^2*binaryCurvature (v u*((n:ℝ)+i-s u+1))) +
        ds*(binaryDensity (v u*((n:ℝ)+i-s u+1))+v u*((n:ℝ)+i-s u+1)*
          binaryCurvature (v u*((n:ℝ)+i-s u+1)))) u := by
    have h₀ := ((hasDerivAt_binaryDensity (mul_neg_of_neg_of_pos hv₀ (by positivity : 0 < (i:ℝ)+1))).comp
      u (hv.mul_const ((i:ℝ)+1))).const_mul ((i:ℝ)+1)
    have h₁ := (((hs.const_sub ((n:ℝ)+i)).add_const 1).mul (axisNumeratorDensity_along hv hs hv₀ n i hs₀))
    have hD := h₀.fun_sub h₁
    exact hD.congr_deriv (by ring)
  refine (HasDerivAt.fun_sum fun i _ => he i).congr_deriv ?_
  unfold axisSpatialCurvature axisCountSpatialCross
  simp only [mul_sum,mul_add]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

end
end Foulkes.FixedScale.Transition
