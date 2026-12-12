import Foulkes.Transition.EmptyCountSaddle

namespace Foulkes.FixedScale.Transition

open Finset Real ContinuousLinearMap
open scoped BigOperators Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differential of an arbitrary fixed weighted mean in the
positive-color alphabet, under simultaneous spatial and count moves. -/
theorem hasFDerivAt_positiveWeightedMean {r d : ℕ} (weight : PositiveAlphabet r d → ℝ)
    {z : E} {ξ : E → ℝ} {W : E → Fin (r+2) → ℝ}
    {Dξ : E →L[ℝ] ℝ} {DW : E →L[ℝ] (Fin (r+2) → ℝ)}
    (hξ : HasFDerivAt ξ Dξ z) (hW : HasFDerivAt W DW z)
    (ha : ∀ i : PositiveAlphabet r d, ξ z+positiveSpatialLog i (W z) < 0) :
    HasFDerivAt (fun y => ∑ i : PositiveAlphabet r d,
        weight i*binaryDensity (ξ y+positiveSpatialLog i (W y)))
      (∑ i : PositiveAlphabet r d, (weight i*binaryCurvature (ξ z+positiveSpatialLog i (W z))) •
        (Dξ+(positiveSpatialLog i).comp DW)) z := by
  apply HasFDerivAt.fun_sum
  intro i _
  have hlog := hξ.add ((positiveSpatialLog i).hasFDerivAt.comp z hW)
  have h := ((hasDerivAt_binaryDensity (ha i)).comp_hasFDerivAt z hlog).const_smul (weight i)
  simpa only [smul_smul,Pi.smul_def,smul_eq_mul,Function.comp_def,Pi.add_apply] using h

private theorem axisNumeratorWeight_hasFDerivAt {z : E} {v s : E → ℝ}
    {Dv Ds : E →L[ℝ] ℝ} (hv : HasFDerivAt v Dv z) (hs : HasFDerivAt s Ds z)
    (n i : ℕ) :
    HasFDerivAt (fun y => v y*((n:ℝ)+i-s y+1))
      (((n:ℝ)+i-s z+1) • Dv-v z • Ds) z := by
  have h := hv.mul ((hs.const_sub ((n:ℝ)+i)).add_const 1)
  refine h.congr_fderiv ?_
  simp only [sub_eq_add_neg,smul_neg]
  abel

/-- Exact differential of the count equation as the spatial logarithm
and the chosen count center move. -/
theorem hasFDerivAt_axisCountDeriv {z : E} {v s : E → ℝ} {Dv Ds : E →L[ℝ] ℝ}
    (hv : HasFDerivAt v Dv z) (hs : HasFDerivAt s Ds z) (hv₀ : v z < 0)
    (d n : ℕ) (hs₀ : s z < (n:ℝ)+1) :
    HasFDerivAt (fun y => axisCountDeriv (v y) d n (s y))
      ((∑ i ∈ range d, binaryDensity (v z*((n:ℝ)+i-s z+1))) • Dv +
        v z • ∑ i ∈ range d, binaryCurvature (v z*((n:ℝ)+i-s z+1)) •
          (((n:ℝ)+i-s z+1) • Dv-v z • Ds)) z := by
  have hsum : HasFDerivAt (fun y => ∑ i ∈ range d, binaryDensity (v y*((n:ℝ)+i-s y+1)))
      (∑ i ∈ range d, binaryCurvature (v z*((n:ℝ)+i-s z+1)) •
        (((n:ℝ)+i-s z+1) • Dv-v z • Ds)) z := by
    apply HasFDerivAt.fun_sum
    intro i _
    have hm : 0 < (n:ℝ)+i-s z+1 := by linarith only [hs₀,Nat.cast_nonneg (α:=ℝ) i]
    have h := (hasDerivAt_binaryDensity (mul_neg_of_neg_of_pos hv₀ hm)).comp_hasFDerivAt z
      (axisNumeratorWeight_hasFDerivAt hv hs n i)
    exact h
  unfold axisCountDeriv
  exact (hv.mul hsum).congr_fderiv (add_comm _ _)

/-- The two finite factors of the zero-color spatial load are smooth
when the spatial log radius is negative and the real count is interior. -/
theorem differentiableAt_axisSpatialLoad {z : E} {v s : E → ℝ}
    (hv : DifferentiableAt ℝ v z) (hs : DifferentiableAt ℝ s z) (hv₀ : v z < 0)
    (d n : ℕ) (hs₀ : s z < (n:ℝ)+1) :
    DifferentiableAt ℝ (fun y => axisSpatialLoad d n (v y) (s y)) z := by
  unfold axisSpatialLoad
  apply DifferentiableAt.fun_sum
  intro i _
  let q := fun y => (n:ℝ)+i-s y+1
  have hq : DifferentiableAt ℝ q z := (hs.const_sub ((n:ℝ)+i)).add_const 1
  have hq₀ : 0 < q z := by
    dsimp only [q]
    linarith only [hs₀,Nat.cast_nonneg (α:=ℝ) i]
  have hx₀ := (hasDerivAt_binaryDensity (mul_neg_of_neg_of_pos hv₀ (by positivity : 0 < (i:ℝ)+1)))
  have h₀ := hx₀.differentiableAt.comp z (hv.mul_const ((i:ℝ)+1))
  have hx₁ := hasDerivAt_binaryDensity (mul_neg_of_neg_of_pos hv₀ hq₀)
  have h₁ := hx₁.differentiableAt.comp z (hv.mul hq)
  exact (h₀.const_mul ((i:ℝ)+1)).sub (hq.mul h₁)

/-- Differentiability of the actual reduced stationary equations at
every interior point of an admissible spatial chart. -/
theorem differentiableAt_emptyCountSaddleResidual {r l : ℕ} (x : Configuration r) (t : ℝ)
    (chart : (Fin l → ℝ) → (Fin (r+2) → ℝ)) (selected : Fin l → Fin (r+2))
    (load scale : Fin l → ℝ) (y : ℝ × (Fin l → ℝ))
    (hchart : DifferentiableAt ℝ chart y.2) (hv : chart y.2 0 < 0)
    (ha : x.scale*y.1 < (x.a:ℝ)+1) (hb : x.scale*y.1 < (x.b:ℝ)+1)
    (h₀ : ∀ i : PositiveAlphabet r x.a,
      interpolatedCountTilt x.a x.b (chart y.2 0) t (x.scale*y.1)+positiveSpatialLog i (chart y.2) < 0)
    (h₁ : ∀ i : PositiveAlphabet r x.b,
      interpolatedCountTilt x.a x.b (chart y.2 0) t (x.scale*y.1)+positiveSpatialLog i (chart y.2) < 0) :
    DifferentiableAt ℝ (emptyCountSaddleResidual x t chart selected load scale) y := by
  let W : (ℝ × (Fin l → ℝ)) → (Fin (r+2) → ℝ) := chart ∘ Prod.snd
  let v (z : ℝ × (Fin l → ℝ)) := W z 0
  let s (z : ℝ × (Fin l → ℝ)) := x.scale*z.1
  let ξ (z : ℝ × (Fin l → ℝ)) := interpolatedCountTilt x.a x.b (v z) t (s z)
  have hW : DifferentiableAt ℝ W y := hchart.comp y differentiableAt_snd
  let p := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (r+2) => ℝ) 0
  have hv' : DifferentiableAt ℝ v y := p.differentiableAt.comp y hW
  have hs : DifferentiableAt ℝ s y := differentiableAt_fst.const_mul x.scale
  have hξ : DifferentiableAt ℝ ξ y := by
    unfold ξ interpolatedCountTilt
    have hd₀ := (hasFDerivAt_axisCountDeriv hv'.hasFDerivAt hs.hasFDerivAt hv x.a x.b hb).differentiableAt
    have hd₁ := (hasFDerivAt_axisCountDeriv hv'.hasFDerivAt hs.hasFDerivAt hv x.b x.a ha).differentiableAt
    exact (hd₀.const_mul (1-t)).add (hd₁.const_mul t)
  have hPos {d : ℕ} (h : ∀ i : PositiveAlphabet r d, ξ y+positiveSpatialLog i (W y) < 0)
      (weight : PositiveAlphabet r d → ℝ) :
      DifferentiableAt ℝ (fun z => ∑ i : PositiveAlphabet r d,
        weight i*binaryDensity (ξ z+positiveSpatialLog i (W z))) y :=
    (hasFDerivAt_positiveWeightedMean weight hξ.hasFDerivAt hW.hasFDerivAt h).differentiableAt
  have hMean {d : ℕ} (h : ∀ i : PositiveAlphabet r d, ξ y+positiveSpatialLog i (W y) < 0) :
      DifferentiableAt ℝ (fun z => positiveCountMean d (fun k => exp (W z k)) (ξ z)) y := by
    simpa only [positiveCountMean,binaryDensity,exp_add,exp_positiveSpatialLog,one_mul] using
      hPos h (fun _ => 1)
  have hLoad {d : ℕ} (h : ∀ i : PositiveAlphabet r d, ξ y+positiveSpatialLog i (W y) < 0)
      (k : Fin (r+2)) : DifferentiableAt ℝ (fun z => positiveSpatialLoad d (W z) (ξ z) k) y :=
    hPos h (fun i => i.val.2.val k)
  have hF : DifferentiableAt ℝ (fun z : ℝ × (Fin l → ℝ) => z.1-
      interpolatedCountMean x.a x.b (fun k => exp (W z k)) t (ξ z)/x.scale) y := by
    unfold interpolatedCountMean
    simp_rw [div_eq_inv_mul]
    exact differentiableAt_fst.sub ((((hMean h₀).const_mul (1-t)).add
      ((hMean h₁).const_mul t)).const_mul x.scale⁻¹)
  have hK (k : Fin (r+2)) : DifferentiableAt ℝ (fun z => mixedSpatialLoad x t (s z) (ξ z) (W z) k) y := by
    unfold mixedSpatialLoad
    apply DifferentiableAt.add _ (hLoad h₁ k |>.const_mul t)
    apply DifferentiableAt.add _ (hLoad h₀ k |>.const_mul (1-t))
    by_cases hk : k = 0
    · simp only [hk,ite_true]
      exact ((differentiableAt_axisSpatialLoad hv' hs hv x.a x.b hb).const_mul (1-t)).add
        ((differentiableAt_axisSpatialLoad hv' hs hv x.b x.a ha).const_mul t)
    · simp only [hk,ite_false]
      exact differentiableAt_const _
  refine hF.prodMk (differentiableAt_pi.mpr fun k => ?_)
  simp_rw [div_eq_inv_mul]
  exact ((hK (selected k)).sub_const (load k)).const_mul (scale k)⁻¹

end
end Foulkes.FixedScale.Transition
