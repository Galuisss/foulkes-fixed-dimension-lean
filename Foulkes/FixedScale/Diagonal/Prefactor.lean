import Foulkes.FixedScale.Diagonal.Match
import Foulkes.FixedScale.LargeBox.Expansion

namespace Foulkes.FixedScale.Diagonal
open Finset Real Filter Topology Foulkes.Finite LargeBox
noncomputable section

variable {r : ℕ} {s : CaseSequence r} {A C T Θ δ : ℝ}

theorem srcComparable (x : Configuration r) :
    (src x).Comparable (tgt x) ((x.b:ℝ)/x.a) := by
  have hb : (x.a:ℝ) ≤ x.b := Nat.cast_le.mpr x.a_le_b
  have hc := (one_le_div x.a_pos).mpr hb
  refine ⟨hc, hb.trans (le_mul_of_one_le_left (x.a_pos.le.trans hb) hc),?_⟩
  rw [div_mul_cancel₀ _ x.a_pos.ne']

theorem sizeRatio_limit (hr : Tendsto (fun t => ((s t).b:ℝ)/(s t).a) atTop (𝓝 1))
    (i : Fin (r+3)) :
    Tendsto (fun t => (src (s t)).sizes i / (tgt (s t)).sizes i) atTop (𝓝 1) := by
  have hu : Tendsto (fun t => (((s t).b:ℝ)/(s t).a)^2) atTop (𝓝 1) := by
    simpa only [one_pow] using hr.pow 2
  have hl : Tendsto (fun t => ((((s t).b:ℝ)/(s t).a)^2)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hu.inv₀ one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun t => ?_) (fun t => ?_)
  · let z := src (s t)
    let y := tgt (s t)
    have h := srcComparable (s t)
    have hp : 0 < (((s t).b:ℝ)/(s t).a)^2 :=
      sq_pos_of_pos (div_pos (y.n_pos) (z.n_pos))
    rw [le_div_iff₀ (y.sizes_pos i),inv_mul_le_iff₀ hp]
    exact y.compare_sizes z (z.comparable_symm y h) i
  · exact (div_le_iff₀ ((tgt (s t)).sizes_pos i)).mpr
      ((src (s t)).compare_sizes (tgt (s t)) (srcComparable (s t)) i)

theorem logRadius_vanish (h : ∀ᶠ t in atTop,
    Controls (src (s t)) A T Θ δ ∧ Controls (tgt (s t)) A T Θ δ)
    (hδ : 0 < δ) (he : Tendsto (fun t => energy (s t)/(s t).a) atTop (𝓝 0))
    (hr : Tendsto (fun t => ((s t).b:ℝ)/(s t).a) atTop (𝓝 1)) (i : Fin (r+3)) :
    Tendsto (fun t => (src (s t)).v i-(tgt (s t)).v i) atTop (𝓝 0) := by
  cases i using Fin.cases with
  | zero => simp only [(src _).eqs.1,(tgt _).eqs.1,sub_self]; exact tendsto_const_nhds
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      have hv := (dense_vanish h he).2
      refine squeeze_zero_norm' ?_ (by simpa using hv.abs)
      filter_upwards with t
      have ha : (1:ℝ) ≤ (s t).a := by
        exact_mod_cast (show 1 ≤ (s t).a from (by decide : 1 ≤ 2).trans (s t).a_ge_two)
      have ht : Color.tilt (src (s t)).v-Color.tilt (tgt (s t)).v =
          -((src (s t)).v (Fin.succ 0)-(tgt (s t)).v (Fin.succ 0)) := by
        unfold Color.tilt
        ring
      rw [Real.norm_eq_abs,ht,abs_neg]
      exact le_mul_of_one_le_left (abs_nonneg _) ha
    | succ i => exact tailLog_vanish h hδ he hr i

theorem radiusRatio_limit {i : Fin (r+3)}
    (h : Tendsto (fun t => (src (s t)).v i-(tgt (s t)).v i) atTop (𝓝 0)) :
    Tendsto (fun t => exp ((src (s t)).v i)/exp ((tgt (s t)).v i)) atTop (𝓝 1) := by
  simpa only [Function.comp_def,exp_zero,exp_sub] using continuous_exp.continuousAt.tendsto.comp h

theorem quotientRadius_vanish {i j : Fin (r+3)} (hij : i < j)
    (hi : Tendsto (fun t => (src (s t)).v i-(tgt (s t)).v i) atTop (𝓝 0))
    (hj : Tendsto (fun t => (src (s t)).v j-(tgt (s t)).v j) atTop (𝓝 0)) :
    Tendsto (fun t => (src (s t)).quotientRadius i j-(tgt (s t)).quotientRadius i j) atTop (𝓝 0) := by
  have hlim := (hj.sub hi).abs
  simp only [sub_self,abs_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards with t
  let z := src (s t)
  let y := tgt (s t)
  have hp : exp (max (z.v j-z.v i) (y.v j-y.v i)) ≤ 1 :=
    exp_le_one_iff.mpr (max_le (sub_nonpos.mpr (z.data.2.1 hij.le))
      (sub_nonpos.mpr (y.data.2.1 hij.le)))
  change ‖exp (z.v j-z.v i)-exp (y.v j-y.v i)‖ ≤ _
  rw [Real.norm_eq_abs]
  have hh := exp_abs_sub_le (z.v j-z.v i) (y.v j-y.v i)
  have ha : z.v j-z.v i-(y.v j-y.v i) = (z.v j-y.v j)-(z.v i-y.v i) := by ring
  rw [ha] at hh
  exact hh.trans (mul_le_of_le_one_left (abs_nonneg _) hp)

theorem adjustmentRatio_limit (h : ∀ i : Fin (r+3),
    Tendsto (fun t => (src (s t)).v i-(tgt (s t)).v i) atTop (𝓝 0)) :
    Tendsto (fun t => exp (adjustment (s t) (src (s t)).v) /
      exp (adjustment (s t) (tgt (s t)).v)) atTop (𝓝 1) := by
  have ht (i : Fin (r+3)) : Tendsto (fun t => ((src (s t)).v i-(tgt (s t)).v i) *
      (weight (s t) i-extraction (s t) i)) atTop (𝓝 0) := by
    have hm := (h i).abs.mul_const (totalShift r+1)
    simp only [abs_zero,zero_mul] at hm
    refine squeeze_zero_norm' ?_ hm
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (adjustment_bound (s t) i) (abs_nonneg _)
  have hs := tendsto_finsetSum (s:=univ) (fun i (_ : i ∈ univ) => ht i)
  simp only [sum_const_zero] at hs
  have hu := continuous_exp.continuousAt.tendsto.comp hs
  simp only [exp_zero,Function.comp_def] at hu
  refine hu.congr (fun t => ?_)
  rw [← exp_sub,adjustment,adjustment,← sum_sub_distrib]
  congr 1
  exact sum_congr rfl (fun i _ => by ring)

theorem gapRatio_from_edge (h : ∀ᶠ t in atTop,
    (src (s t)).Regular A ∧ (tgt (s t)).Regular A) {i j : Fin (r+3)} (hij : i < j)
    (hr : Tendsto (fun t => exp ((src (s t)).v i)/exp ((tgt (s t)).v i)) atTop (𝓝 1))
    (he : Tendsto (fun t => (tgt (s t)).edgeSum i j/(src (s t)).edgeSum i j) atTop (𝓝 1)) :
    Tendsto (fun t => (src (s t)).gap i j/(tgt (s t)).gap i j) atTop (𝓝 1) := by
  have ht := hr.mul he
  simp only [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [h] with t ht
  let z := src (s t)
  let y := tgt (s t)
  have heq : (1-z.quotientRadius i j)*z.edgeSum i j =
      (1-y.quotientRadius i j)*y.edgeSum i j :=
    (z.edge_identity hij).symm.trans (y.edge_identity hij)
  have hz := ((weight_pos (s t) i).trans_le (z.edge_ge_load hij)).ne'
  have hy : 1-y.quotientRadius i j ≠ 0 :=
    sub_ne_zero.mpr (exp_lt_one_iff.mpr
      (sub_neg.mpr (y.v_strict ht.2 hij))).ne'
  change exp (z.v i)/exp (y.v i)* (y.edgeSum i j / z.edgeSum i j) = z.gap i j / y.gap i j
  rw [z.gap_eq,y.gap_eq]
  field_simp
  linear_combination -heq

theorem prefactorRatio_from_edge (h : ∀ᶠ t in atTop,
    (src (s t)).Regular A ∧ (tgt (s t)).Regular A)
    (hr : Tendsto (fun t => ((s t).b:ℝ)/(s t).a) atTop (𝓝 1))
    (hv : ∀ i : Fin (r+3), Tendsto (fun t => (src (s t)).v i-(tgt (s t)).v i) atTop (𝓝 0))
    (he : ∀ i j : Fin (r+3), i < j →
      Tendsto (fun t => (tgt (s t)).edgeSum i j/(src (s t)).edgeSum i j) atTop (𝓝 1)) :
    Tendsto (fun t => (src (s t)).prefactor/(tgt (s t)).prefactor) atTop (𝓝 1) := by
  have hprod := tendsto_finsetProd (s:=univ) (fun i (_ : i ∈ univ) =>
    tendsto_finsetProd (s:=Ioi i) fun j hj =>
      gapRatio_from_edge h (mem_Ioi.mp hj) (radiusRatio_limit (hv i)) (he i j (mem_Ioi.mp hj)))
  have hsize := tendsto_finsetProd (s:=univ) (fun i (_ : i ∈ univ) => sizeRatio_limit hr i)
  simp only [prod_const_one] at hprod hsize
  have ht := ((adjustmentRatio_limit hv).mul hprod).div hsize one_ne_zero
  simp only [one_mul,div_one] at ht
  refine ht.congr' ?_
  filter_upwards [h] with t ht
  have hz := (src (s t)).sizes_prod_pos.ne'
  have hy := (tgt (s t)).sizes_prod_pos.ne'
  have hp := ((tgt (s t)).leading_pos ht.2).ne'
  have hh : ((2:ℝ)*π)^(r+3) ≠ 0 := by positivity
  change (exp (adjustment (s t) (src (s t)).v) / exp (adjustment (s t) (tgt (s t)).v) *
      (∏ i, ∏ j ∈ Ioi i, (src (s t)).gap i j/(tgt (s t)).gap i j)) /
      (∏ i, (src (s t)).sizes i/(tgt (s t)).sizes i) = _
  simp only [prod_div_distrib]
  change (exp (adjustment (s t) (src (s t)).v) / exp (adjustment (s t) (tgt (s t)).v) *
      ((src (s t)).leading/(tgt (s t)).leading)) /
      ((∏ i, (src (s t)).sizes i)/(∏ i, (tgt (s t)).sizes i)) = _
  rw [Saddle.prefactor,Saddle.prefactor]
  field_simp

end
end Foulkes.FixedScale.Diagonal
