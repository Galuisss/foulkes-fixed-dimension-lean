import Foulkes.Transition.EmptyCurve.Equations
import Mathlib.Analysis.Calculus.DerivativeTest

namespace Foulkes.FixedScale.Transition.EmptyCurve

open Finset Real Set ContinuousLinearMap
open scoped BigOperators Classical
noncomputable section

private def colorDirection {r : ℕ} (d : ℕ) (z e : Coordinates r) : ℝ :=
  ∑ i : PositiveAlphabet r d, (e.2.2+positiveSpatialLog i e.1)*
    binaryDensity (z.2.2+positiveSpatialLog i z.1)

private theorem colorDirection_eq {r : ℕ} (d : ℕ) (z e : Coordinates r) :
    colorDirection d z e =
      e.2.2*positiveCountMean d (fun k => exp (z.1 k)) z.2.2 +
        ∑ k, e.1 k*positiveSpatialLoad d z.1 z.2.2 k := by
  have hmean : positiveCountMean d (fun k => exp (z.1 k)) z.2.2 =
      ∑ i : PositiveAlphabet r d, binaryDensity (z.2.2+positiveSpatialLog i z.1) := by
    simp only [positiveCountMean,binaryDensity,exp_add,exp_positiveSpatialLog]
  rw [hmean]
  simp only [colorDirection, positiveSpatialLoad, positiveSpatialLog_apply,
    add_mul, sum_add_distrib, mul_sum, sum_mul]
  rw [sum_comm (s:=(univ : Finset (Fin (r+2))))]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

private def axisDirection {r : ℕ} (d n : ℕ) (z e : Coordinates r) : ℝ :=
  e.1 0*axisSpatialLoad d n (z.1 0) z.2.1 - e.2.1*axisCountDeriv (z.1 0) d n z.2.1

private theorem pair_residual_eq {r : ℕ} (x : Configuration r) (W : Fin (r+2) → ℝ)
    (t : ℝ) (z e : Coordinates r) :
    pair e (residual x W t z) =
      (1-t)*axisDirection x.a x.b z e + t*axisDirection x.b x.a z e +
      ((1-t)*colorDirection x.a z e + t*colorDirection x.b z e) +
      (e.2.1*z.2.2 - e.2.2*z.2.1) - ∑ k, e.1 k*W k := by
  simp only [pair_apply,residual,Pi.sub_apply, mixedSpatialLoad, axisDirection,
    interpolatedCountTilt, interpolatedCountMean, colorDirection_eq]
  simp only [mul_sub, sum_sub_distrib, mul_add, sum_add_distrib, mul_ite, mul_zero,
    sum_ite_eq']
  simp only [← mul_assoc]
  have h (d : ℕ) (c : ℝ) :
      (∑ k, e.1 k*c*positiveSpatialLoad d z.1 z.2.2 k) =
        c*∑ k, e.1 k*positiveSpatialLoad d z.1 z.2.2 k := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  rw [h,h]
  split
  · ring
  · rename_i hn
    exact (hn (Finset.mem_univ _)).elim

private def axisQuadratic {r : ℕ} (d n : ℕ) (z e : Coordinates r) : ℝ :=
  (e.1 0)^2*axisSpatialCurvature d n (z.1 0) z.2.1 +
    (e.2.1)^2*axisCenterCurvature d n (z.1 0) z.2.1

def quadratic {r : ℕ} (x : Configuration r) (t : ℝ) (z e : Coordinates r) : ℝ :=
  (1-t)*axisQuadratic x.a x.b z e + t*axisQuadratic x.b x.a z e +
    ((1-t)*positiveCountSpatialQuadratic x.a z.1 z.2.2 e.1 e.2.2 +
      t*positiveCountSpatialQuadratic x.b z.1 z.2.2 e.1 e.2.2)

private theorem axisDirection_hasDerivAt {r : ℕ} {z : ℝ → Coordinates r} {u : ℝ}
    {e : Coordinates r} (hw : HasDerivAt (fun v => (z v).1 0) (e.1 0) u)
    (hs : HasDerivAt (fun v => (z v).2.1) e.2.1 u)
    (hv : (z u).1 0 < 0) (d n : ℕ) (hcount : (z u).2.1 < (n:ℝ)+1) :
    HasDerivAt (fun v => axisDirection d n (z v) e) (axisQuadratic d n (z u) e) u := by
  have hL := axisSpatialLoad_hasDerivAt_along hw hs hv d n hcount
  have hC := axisCountDeriv_hasDerivAt_along hw hs hv d n hcount
  refine ((hL.const_mul (e.1 0)).sub (hC.const_mul e.2.1)).congr_deriv ?_
  unfold axisQuadratic
  ring

private theorem colorDirection_hasDerivAt {r d : ℕ} {z : ℝ → Coordinates r} {u : ℝ}
    {e : Coordinates r} (hw : HasDerivAt (fun v => (z v).1) e.1 u)
    (hξ : HasDerivAt (fun v => (z v).2.2) e.2.2 u)
    (hp : ∀ i : PositiveAlphabet r d, (z u).2.2+positiveSpatialLog i (z u).1 < 0) :
    HasDerivAt (fun v => colorDirection d (z v) e)
      (positiveCountSpatialQuadratic d (z u).1 (z u).2.2 e.1 e.2.2) u := by
  unfold colorDirection positiveCountSpatialQuadratic
  apply HasDerivAt.fun_sum
  intro i _
  have h := (hasDerivAt_binaryDensity (hp i)).comp u
    (hξ.add ((positiveSpatialLog i).hasFDerivAt.comp_hasDerivAt u hw))
  refine (h.const_mul (e.2.2+positiveSpatialLog i e.1)).congr_deriv ?_
  ring

/-- Along a line, pairing the residual with the direction cancels both mixed partials. -/
theorem hasDerivAt_pair_residual {r : ℕ} (x : Configuration r) (W : Fin (r+2) → ℝ) (t : ℝ)
    {z : ℝ → Coordinates r} {u : ℝ} {e : Coordinates r} (hz : HasDerivAt z e u)
    (hv : (z u).1 0 < 0) (ha : (z u).2.1 < (x.a:ℝ)+1) (hb : (z u).2.1 < (x.b:ℝ)+1)
    (hp : ∀ i : PositiveAlphabet r x.a, (z u).2.2+positiveSpatialLog i (z u).1 < 0)
    (hq : ∀ i : PositiveAlphabet r x.b, (z u).2.2+positiveSpatialLog i (z u).1 < 0) :
    HasDerivAt (fun v => pair e (residual x W t (z v))) (quadratic x t (z u) e) u := by
  have hw := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt u hz
  have hv' := (ContinuousLinearMap.proj 0).hasFDerivAt.comp_hasDerivAt u hw
  have hsc := (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivAt u hz
  have hs := (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp_hasDerivAt u hsc
  have hξ := (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivAt u hsc
  have hA := axisDirection_hasDerivAt hv' hs hv x.a x.b hb
  have hB := axisDirection_hasDerivAt hv' hs hv x.b x.a ha
  have hP := colorDirection_hasDerivAt hw hξ hp
  have hQ := colorDirection_hasDerivAt hw hξ hq
  simp_rw [pair_residual_eq]
  refine ((((hA.const_mul (1-t)).add (hB.const_mul t)).add
    ((hP.const_mul (1-t)).add (hQ.const_mul t))).add
    ((hξ.const_mul e.2.1).sub (hs.const_mul e.2.2)) |>.sub_const _).congr_deriv ?_
  change quadratic x t (z u) e + (e.2.1*e.2.2-e.2.2*e.2.1) = quadratic x t (z u) e
  ring

private theorem positiveCurvature {v : ℝ} (hv : v < 0) : 0 < binaryCurvature v :=
  div_pos (exp_pos _) (sq_pos_of_pos (sub_pos.mpr (exp_lt_one_iff.mpr hv)))

private theorem axisQuadratic_nonneg {r : ℕ} {d n : ℕ} {z e : Coordinates r}
    (hw : z.1 0 < 0) (hs : z.2.1 ≤ n) : 0 ≤ axisQuadratic d n z e :=
  add_nonneg (mul_nonneg (sq_nonneg _) (axisSpatialCurvature_nonneg hw d n hs))
    (mul_nonneg (sq_nonneg _) (axisCenterCurvature_nonneg _ _ _ _))

private theorem axisQuadratic_pos {r : ℕ} {d n : ℕ} {z e : Coordinates r}
    (hd : 0 < d) (hw : z.1 0 < 0) (hs : z.2.1 ≤ n) (he : e.2.1 ≠ 0) :
    0 < axisQuadratic d n z e := by
  have hpos : 0 < (n:ℝ)+0-z.2.1+1 := by linarith only [hs]
  have hzero := positiveCurvature (mul_neg_of_neg_of_pos hw hpos)
  have hz : 0 < axisCenterCurvature d n (z.1 0) z.2.1 := by
    unfold axisCenterCurvature
    refine mul_pos (sq_pos_of_ne_zero hw.ne) (hzero.trans_le ?_)
    simpa only [Nat.cast_zero] using
      (single_le_sum (s:=range d)
        (a:=0) (f:=fun i : ℕ => binaryCurvature (z.1 0*((n:ℝ)+i-z.2.1+1)))
        (fun i _ => div_nonneg (exp_pos _).le (sq_nonneg _)) (mem_range.mpr hd))
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (axisSpatialCurvature_nonneg hw d n hs))
    (mul_pos (sq_pos_of_ne_zero he) hz)

private theorem colorQuadratic_nonneg {r d : ℕ} {z e : Coordinates r} :
    0 ≤ positiveCountSpatialQuadratic d z.1 z.2.2 e.1 e.2.2 :=
  sum_nonneg fun _ _ => mul_nonneg (div_nonneg (exp_pos _).le (sq_nonneg _)) (sq_nonneg _)

private theorem colorQuadratic_pos {r d : ℕ} (hd : 2 ≤ d) {z e : Coordinates r}
    (hz : ∀ i : PositiveAlphabet r d, z.2.2+positiveSpatialLog i z.1 < 0)
    (he : e.1 ≠ 0 ∨ e.2.2 ≠ 0) :
    0 < positiveCountSpatialQuadratic d z.1 z.2.2 e.1 e.2.2 := by
  obtain ⟨i,hi⟩ : ∃ i : PositiveAlphabet r d, e.2.2+positiveSpatialLog i e.1 ≠ 0 := by
    by_contra! h
    have hsep := positiveAlphabet_affine_separates hd e.1 e.2.2 h
    exact he.elim (fun h => h hsep.2) (fun h => h hsep.1)
  refine (mul_pos (positiveCurvature (hz i)) (sq_pos_of_ne_zero hi)).trans_le ?_
  apply single_le_sum (f:=fun j : PositiveAlphabet r d =>
    binaryCurvature (z.2.2+positiveSpatialLog j z.1)*(e.2.2+positiveSpatialLog j e.1)^2)
  · exact fun j _ => mul_nonneg (positiveCurvature (hz j)).le (sq_nonneg _)
  · exact mem_univ i

private theorem blend_pos {a b t : ℝ} (ht : t ∈ Set.Icc 0 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1-t)*a+t*b := by
  have h := add_le_add (mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (min_le_right a b) ht.1)
  exact (lt_min ha hb).trans_le (by linarith only [h])

theorem quadratic_pos {r : ℕ} (x : Configuration r) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    {z e : Coordinates r} (hw : z.1 0 < 0) (hs : z.2.1 ≤ x.a)
    (hp : ∀ i : PositiveAlphabet r x.a, z.2.2+positiveSpatialLog i z.1 < 0)
    (hq : ∀ i : PositiveAlphabet r x.b, z.2.2+positiveSpatialLog i z.1 < 0)
    (he : e ≠ 0) : 0 < quadratic x t z e := by
  have hsB : z.2.1 ≤ x.b := hs.trans (by exact_mod_cast x.a_le_b)
  have ha := x.a_ge_two
  have hb := ha.trans x.a_le_b
  have hAxis : 0 ≤ (1-t)*axisQuadratic x.a x.b z e+t*axisQuadratic x.b x.a z e :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (axisQuadratic_nonneg hw hsB))
      (mul_nonneg ht.1 (axisQuadratic_nonneg hw hs))
  have hColor : 0 ≤ (1-t)*positiveCountSpatialQuadratic x.a z.1 z.2.2 e.1 e.2.2+
      t*positiveCountSpatialQuadratic x.b z.1 z.2.2 e.1 e.2.2 :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) colorQuadratic_nonneg)
      (mul_nonneg ht.1 colorQuadratic_nonneg)
  by_cases hc : e.1 ≠ 0 ∨ e.2.2 ≠ 0
  · exact add_pos_of_nonneg_of_pos hAxis
      (blend_pos ht (colorQuadratic_pos ha hp hc) (colorQuadratic_pos hb hq hc))
  · push Not at hc
    have hcount : e.2.1 ≠ 0 := by
      intro hz
      exact he (Prod.ext hc.1 (Prod.ext hz hc.2))
    exact add_pos_of_pos_of_nonneg
      (blend_pos ht (axisQuadratic_pos (by omega) hw hsB hcount)
        (axisQuadratic_pos (by omega) hw hs hcount)) hColor

end
end Foulkes.FixedScale.Transition.EmptyCurve
