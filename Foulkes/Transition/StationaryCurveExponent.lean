import Foulkes.Transition.MixedSpatialLoad

namespace Foulkes.FixedScale.Transition

open Finset Real ContinuousLinearMap
open scoped BigOperators Classical
noncomputable section

theorem axisLogReal_hasDerivAt_along {t : ℝ} {v s : ℝ → ℝ} {dv ds : ℝ}
    (hv : HasDerivAt v dv t) (hs : HasDerivAt s ds t) (hv₀ : v t < 0)
    (d n : ℕ) (hs₀ : s t < (n:ℝ)+1) :
    HasDerivAt (fun u => axisLogReal (v u) d n (s u))
      (dv*axisSpatialLoad d n (v t) (s t)+ds*axisCountDeriv (v t) d n (s t)) t := by
  simp only [axisLogReal_eq_binaryPotential]
  have he (i : ℕ) :
      HasDerivAt (fun u => binaryPotential (v u*((i:ℝ)+1)) -
        binaryPotential (v u*((n:ℝ)+i-s u+1)))
        (binaryDensity (v t*((i:ℝ)+1))*(dv*((i:ℝ)+1)) -
          binaryDensity (v t*((n:ℝ)+i-s t+1))*(((n:ℝ)+i-s t+1)*dv-v t*ds)) t := by
    have hin : 0 < (n:ℝ)+i-s t+1 := by linarith only [hs₀,Nat.cast_nonneg (α:=ℝ) i]
    have h₀ := (hasDerivAt_binaryPotential (mul_neg_of_neg_of_pos hv₀ (by positivity : 0 < (i:ℝ)+1))).comp
      t (hv.mul_const ((i:ℝ)+1))
    have h₁ := (hasDerivAt_binaryPotential (mul_neg_of_neg_of_pos hv₀ hin)).comp t
      (hv.mul (((hs.const_sub ((n:ℝ)+i)).add_const 1)))
    have hh := h₀.fun_sub h₁
    change HasDerivAt (fun u => binaryPotential (v u*((i:ℝ)+1)) -
      binaryPotential (v u*((n:ℝ)+i-s u+1))) _ t at hh
    exact hh.congr_deriv (by ring)
  refine (HasDerivAt.fun_sum fun i _ => he i).congr_deriv ?_
  rw [axisSpatialLoad,axisCountDeriv,← mul_assoc ds,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem positiveCountPressure_hasDerivAt_along {r d : ℕ} {t : ℝ}
    {ξ : ℝ → ℝ} {w : ℝ → Fin (r+2) → ℝ} {dξ : ℝ} {dw : Fin (r+2) → ℝ}
    (hξ : HasDerivAt ξ dξ t) (hw : HasDerivAt w dw t)
    (ha : ∀ i : PositiveAlphabet r d, ξ t+positiveSpatialLog i (w t) < 0) :
    HasDerivAt (fun u => positiveCountPressure d (fun j => exp (w u j)) (ξ u))
      (dξ*positiveCountMean d (fun j => exp (w t j)) (ξ t) +
        ∑ j, dw j*positiveSpatialLoad d (w t) (ξ t) j) t := by
  have ht (i : PositiveAlphabet r d) :
      HasDerivAt (fun u => binaryPotential (ξ u+positiveSpatialLog i (w u)))
        (binaryDensity (ξ t+positiveSpatialLog i (w t))*(dξ+positiveSpatialLog i dw)) t := by
    have h := (hasDerivAt_binaryPotential (ha i)).comp t
      (hξ.add ((positiveSpatialLog i).hasFDerivAt.comp_hasDerivAt t hw))
    exact h
  have he (u : ℝ) : positiveCountPressure d (fun j => exp (w u j)) (ξ u) =
      ∑ i : PositiveAlphabet r d, binaryPotential (ξ u+positiveSpatialLog i (w u)) := by
    simp only [positiveCountPressure,binaryPotential,exp_add,exp_positiveSpatialLog]
  simp only [he]
  refine (HasDerivAt.fun_sum fun i _ => ht i).congr_deriv ?_
  have hc : positiveCountMean d (fun j => exp (w t j)) (ξ t) =
      ∑ i : PositiveAlphabet r d, binaryDensity (ξ t+positiveSpatialLog i (w t)) := by
    simp only [positiveCountMean,binaryDensity,exp_add,exp_positiveSpatialLog]
  let B (i : PositiveAlphabet r d) := binaryDensity (ξ t+positiveSpatialLog i (w t))
  rw [hc]
  change (∑ i, B i*(dξ+positiveSpatialLog i dw)) =
    dξ*(∑ i, B i)+∑ j, dw j*(∑ i, (i.val.2.val j:ℝ)*B i)
  simp only [positiveSpatialLog_apply,mul_add,mul_sum,sum_add_distrib]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (j : Fin (r+2)) (i : PositiveAlphabet r d) =>
    dw j*((i.val.2.val j:ℝ)*B i))]
  simp only [mul_comm dξ]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- At a differentiable mixed stationary curve, the derivative of the
Legendre exponent is the negative real insertion of the count formula. -/
theorem mixedStationaryExponent_hasDerivAt_of_stationaryWork {r : ℕ} (x : Configuration r)
    (L : Fin (r+2) → ℝ) {s ξ : ℝ → ℝ} {w : ℝ → Fin (r+2) → ℝ}
    {t ds dξ : ℝ} {dw : Fin (r+2) → ℝ}
    (hs : HasDerivAt s ds t) (hξ : HasDerivAt ξ dξ t) (hw : HasDerivAt w dw t)
    (hv : w t 0 < 0) (hsa : s t < (x.a:ℝ)+1) (hsb : s t < (x.b:ℝ)+1)
    (h₀ : ∀ i : PositiveAlphabet r x.a, ξ t+positiveSpatialLog i (w t) < 0)
    (h₁ : ∀ i : PositiveAlphabet r x.b, ξ t+positiveSpatialLog i (w t) < 0)
    (hCount : interpolatedCountMean x.a x.b (fun k => exp (w t k)) t (ξ t) = s t)
    (hTilt : interpolatedCountTilt x.a x.b (w t 0) t (s t) = ξ t)
    (hSpace : (∑ k, L k*dw k) = ∑ k, mixedSpatialLoad x t (s t) (ξ t) (w t) k*dw k) :
    HasDerivAt (fun u => mixedAxisPressure x (w u 0) u (s u) +
        mixedColorPressure x u (fun k => exp (w u k)) (ξ u) -
        s u*ξ u - ∑ k, L k*w u k)
      (axisLogReal (w t 0) x.b x.a (s t)-axisLogReal (w t 0) x.a x.b (s t)+
        (positiveCountPressure x.b (fun k => exp (w t k)) (ξ t)-
          positiveCountPressure x.a (fun k => exp (w t k)) (ξ t))) t := by
  let p := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (r+2) => ℝ) 0
  have hW : HasDerivAt (fun u => w u 0) (dw 0) t := p.hasFDerivAt.comp_hasDerivAt t hw
  have hA := axisLogReal_hasDerivAt_along hW hs hv x.a x.b hsb
  have hB := axisLogReal_hasDerivAt_along hW hs hv x.b x.a hsa
  have hP := positiveCountPressure_hasDerivAt_along hξ hw h₀
  have hQ := positiveCountPressure_hasDerivAt_along hξ hw h₁
  have hT := hasDerivAt_id t
  have hU := hT.const_sub 1
  have hL : HasDerivAt (fun u => ∑ k, L k*w u k) (∑ k, L k*dw k) t := by
    apply HasDerivAt.fun_sum
    intro k _
    let p := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (r+2) => ℝ) k
    exact (p.hasFDerivAt.comp_hasDerivAt t hw).const_mul (L k)
  have h := (((hU.mul hA).add (hT.mul hB)).add ((hU.mul hP).add (hT.mul hQ))).sub (hs.mul hξ) |>.sub hL
  refine h.congr_deriv ?_
  simp only [id,one_mul,neg_mul]
  have hSpatial : (∑ k, L k*dw k) =
      (1-t)*(dw 0*axisSpatialLoad x.a x.b (w t 0) (s t) +
        ∑ k, dw k*positiveSpatialLoad x.a (w t) (ξ t) k) +
      t*(dw 0*axisSpatialLoad x.b x.a (w t 0) (s t) +
        ∑ k, dw k*positiveSpatialLoad x.b (w t) (ξ t) k) := by
    rw [hSpace]
    simp only [mixedSpatialLoad,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
    simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    simp only [mul_comm (dw _) (positiveSpatialLoad _ _ _ _)]
    ring
  rw [hSpatial]
  unfold interpolatedCountMean at hCount
  unfold interpolatedCountTilt at hTilt
  linarith only [congrArg (dξ*·) hCount,congrArg (ds*·) hTilt]

/-- At a mixed stationary point the exponent differentiates to the
primitive interpolation insertion. Spatial coordinates whose radii
are fixed along the curve need no load equation. -/
theorem mixedStationaryExponent_hasDerivAt {r : ℕ} (x : Configuration r)
    (L : Fin (r+2) → ℝ) {s ξ : ℝ → ℝ} {w : ℝ → Fin (r+2) → ℝ}
    {t ds dξ : ℝ} {dw : Fin (r+2) → ℝ}
    (hs : HasDerivAt s ds t) (hξ : HasDerivAt ξ dξ t) (hw : HasDerivAt w dw t)
    (hv : w t 0 < 0) (hsa : s t < (x.a:ℝ)+1) (hsb : s t < (x.b:ℝ)+1)
    (h₀ : ∀ i : PositiveAlphabet r x.a, ξ t+positiveSpatialLog i (w t) < 0)
    (h₁ : ∀ i : PositiveAlphabet r x.b, ξ t+positiveSpatialLog i (w t) < 0)
    (hCount : interpolatedCountMean x.a x.b (fun k => exp (w t k)) t (ξ t) = s t)
    (hTilt : interpolatedCountTilt x.a x.b (w t 0) t (s t) = ξ t)
    (hSpace : ∀ k, dw k = 0 ∨ mixedSpatialLoad x t (s t) (ξ t) (w t) k = L k) :
    HasDerivAt (fun u => mixedAxisPressure x (w u 0) u (s u) +
        mixedColorPressure x u (fun k => exp (w u k)) (ξ u) -
        s u*ξ u - ∑ k, L k*w u k)
      (axisLogReal (w t 0) x.b x.a (s t)-axisLogReal (w t 0) x.a x.b (s t)+
        (positiveCountPressure x.b (fun k => exp (w t k)) (ξ t)-
          positiveCountPressure x.a (fun k => exp (w t k)) (ξ t))) t := by
  apply mixedStationaryExponent_hasDerivAt_of_stationaryWork x L hs hξ hw hv hsa hsb h₀ h₁ hCount hTilt
  apply sum_congr rfl
  intro k _
  rcases hSpace k with h | h
  · simp only [h,mul_zero]
  · rw [h]

end
end Foulkes.FixedScale.Transition
