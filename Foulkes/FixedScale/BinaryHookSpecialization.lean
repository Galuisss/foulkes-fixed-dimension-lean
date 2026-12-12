import Foulkes.FixedScale.BinaryHookContent
import Foulkes.FixedScale.BinaryCauchyTerms

open Foulkes.Finite Filter Topology
open scoped BigOperators

namespace Foulkes.FixedScale

noncomputable def binaryComplexQuantum (z : ℂ) (t : ℕ) : ℂ :=
  (t : ℂ)*normalizedSinh ((t : ℂ)*z/2)

@[simp]
theorem binaryComplexQuantum_zero (t : ℕ) : binaryComplexQuantum 0 t = (t : ℂ) := by
  simp [binaryComplexQuantum]

private theorem binaryComplexQuantum_mul_eq_sinh {z : ℂ} (hz : z ≠ 0) {t : ℕ} (ht : 0 < t) :
    z*binaryComplexQuantum z t = 2*Complex.sinh ((t : ℂ)*z/2) := by
  have ht₀ : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [binaryComplexQuantum, normalizedSinh,
    ite_eq_right (div_ne_zero (mul_ne_zero ht₀ hz) (by norm_num))]
  field_simp

private theorem binaryComplexQuantum_ne_zero {z : ℂ} (hz : 0 < z.re) {t : ℕ} (ht : 0 < t) :
    binaryComplexQuantum z t ≠ 0 := by
  have hz₀ : z ≠ 0 := fun h ↦ by simp [h] at hz
  intro he
  have h := binaryComplexQuantum_mul_eq_sinh hz₀ ht
  rw [he, mul_zero, Complex.sinh, eq_comm, mul_eq_zero] at h
  have h₁ : Complex.exp ((t : ℂ)*z/2) = Complex.exp (-((t : ℂ)*z/2)) := by
    have h₀ := h.resolve_left two_ne_zero
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp h₀).resolve_right two_ne_zero)
  have hm := congrArg norm h₁
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at hm
  have hm' := Real.exp_injective hm
  have hp : 0 < (((t : ℂ)*z/2)).re := by
    have hp' : (0 : ℝ) < t := by exact_mod_cast ht
    simpa only [show ((2 : ℂ)) = ((2 : ℝ) : ℂ) from rfl, Complex.div_ofReal_re,
      Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] using
      div_pos (mul_pos hp' hz) (by norm_num : (0 : ℝ) < 2)
  linarith only [hm',hp]

noncomputable def centeredGeometricAlphabet (s : ℕ) (z : ℂ) (i : Fin s) : ℂ :=
  Complex.exp (((s-1 : ℕ) : ℂ)*z/2)*(Complex.exp (-z))^i.val

private theorem sum_pair_exponents {s : ℕ} (f : Fin s → ℂ) :
    (∑ i : Fin s, ∑ j ∈ Finset.Ioi i, (f i+f j)) =
      ((s-1 : ℕ) : ℂ)*(∑ i, f i) := by
  have hfirst (i : Fin s) :
      (∑ _j ∈ Finset.Ioi i, f i) = (weightStaircase s i : ℂ)*f i := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have h : (Finset.Ioi i).card = weightStaircase s i := by
      cases s with
      | zero => exact Fin.elim0 i
      | succ s =>
        rw [show Finset.Ioi i = Finset.Ioc i (Fin.last s) by ext j; simp [Fin.le_last],
          Fin.card_Ioc]
        simp [weightStaircase]
    rw [h]
  have hsecond :
      (∑ i : Fin s, ∑ j ∈ Finset.Ioi i, f j) = ∑ j : Fin s, (j.val : ℂ)*f j := by
    calc
      _ = ∑ i : Fin s, ∑ j : Fin s, if i < j then f j else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp
      _ = ∑ j : Fin s, ∑ i : Fin s, if i < j then f j else 0 := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_filter]
        have hset : Finset.univ.filter (fun i : Fin s ↦ i < j) = Finset.Iio j := by ext i; simp
        rw [hset, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  simp_rw [Finset.sum_add_distrib, hfirst]
  rw [hsecond, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_mul]
  congr 1
  exact_mod_cast (show weightStaircase s i + i.val = s-1 by
    have := i.isLt
    unfold weightStaircase
    omega)

private theorem geometricAlternant_centered_product {s : ℕ} (l : Fin s → ℕ)
    (hl : StrictAnti l) {z : ℂ} (hz : z ≠ 0) :
    (complexAlternant l).eval (centeredGeometricAlphabet s z) =
      ∏ i : Fin s, ∏ j ∈ Finset.Ioi i, z*binaryComplexQuantum z (l i-l j) := by
  unfold centeredGeometricAlphabet
  rw [eval_complexAlternant_geometric]
  have hscale : Complex.exp (((s-1 : ℕ) : ℂ)*z/2)^(∑ i, l i) =
      ∏ i : Fin s, ∏ j ∈ Finset.Ioi i, Complex.exp (((l i : ℂ)+(l j : ℂ))*z/2) := by
    rw [← Complex.exp_nat_mul]
    simp_rw [← Complex.exp_sum, ← Finset.sum_div, ← Finset.sum_mul, sum_pair_exponents]
    congr 1
    push_cast
    ring
  rw [hscale, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hji := hl (Finset.mem_Ioi.mp hj)
  rw [binaryComplexQuantum_mul_eq_sinh hz (Nat.sub_pos_of_lt hji), Complex.sinh, mul_sub,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
    Nat.cast_sub hji.le]
  have h₀ : ((l i : ℂ)+(l j : ℂ))*z/2+(l j : ℂ)*(-z) = ((l i : ℂ)-(l j : ℂ))*z/2 := by ring
  have h₁ : ((l i : ℂ)+(l j : ℂ))*z/2+(l i : ℂ)*(-z) = -(((l i : ℂ)-(l j : ℂ))*z/2) := by ring
  rw [h₀,h₁]
  ring

theorem binaryColorContourAlphabet_eq_centeredGeometric (d v : ℕ) (β θ : ℝ) :
    binaryColorContourAlphabet d v β θ =
      centeredGeometricAlphabet (d-v+1) (binaryVerticalPoint β θ) := by
  funext i
  unfold binaryColorContourAlphabet centeredGeometricAlphabet binaryVerticalPoint
  rw [binaryHeadOnContour_eq_exp, Fin.cons_zero]
  change Complex.exp (_/2)^(d-v)*(Complex.exp (-_/2)/Complex.exp (_/2))^i.val = _
  rw [← Complex.exp_sub, ← Complex.exp_nat_mul, Nat.add_sub_cancel]
  have h (z : ℂ) : -z/2-z/2=-z := by ring
  rw [h]
  congr 1
  congr 1
  ring

/-- The actual centered geometric Schur specialization is the
hook-content product at every nonzero point where the quantum integers
in the specialization have no zeros. -/
theorem binaryColorSchurFactor_eq_hookContent {d v : ℕ} {rows : Fin (d-v+1) → ℕ}
    (hrows : Antitone rows) {β θ : ℝ} (hz : binaryVerticalPoint β θ ≠ 0)
    (hQ : ∀ t, 0 < t → binaryComplexQuantum (binaryVerticalPoint β θ) t ≠ 0) :
    binaryColorSchurFactor d v (binaryShiftedPartition rows) β θ =
      ∏ i, ∏ c ∈ Finset.range (rows i),
        binaryComplexQuantum (binaryVerticalPoint β θ) (binaryHookContent i c) /
          binaryComplexQuantum (binaryVerticalPoint β θ) (binaryHookLength rows i c) := by
  let s := d-v+1
  let z := binaryVerticalPoint β θ
  let q := binaryComplexQuantum z
  have hδ : ∀ i j : Fin s, i < j →
      weightStaircase s i - weightStaircase s j = j.val-i.val := by
    intro i j hij
    have h₀ := i.isLt
    have h₁ := j.isLt
    have h₂ : i.val < j.val := hij
    unfold weightStaircase
    omega
  have hden : (complexAlternant (weightStaircase s)).eval (centeredGeometricAlphabet s z) ≠ 0 := by
    rw [geometricAlternant_centered_product _ (weightStaircase_strictAnti s) hz]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      mul_ne_zero hz (hQ _ (Nat.sub_pos_of_lt (weightStaircase_strictAnti s (Finset.mem_Ioi.mp hj))))
  unfold binaryColorSchurFactor
  rw [binaryColorContourAlphabet_eq_centeredGeometric,
    ← complexAlternant_div_eq_schurBranchValue _ (binaryShiftedPartition_strictAnti hrows) _ hden,
    geometricAlternant_centered_product _ (binaryShiftedPartition_strictAnti hrows) hz,
    geometricAlternant_centered_product _ (weightStaircase_strictAnti _) hz,
    ← Finset.prod_div_distrib, binaryHook_content_product hrows q hQ]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [hδ i j (Finset.mem_Ioi.mp hj), mul_div_mul_left _ _ hz]
  rfl

theorem binaryColorSchurFactor_eq_hookContent_positiveTilt {d v : ℕ} {rows : Fin (d-v+1) → ℕ}
    (hrows : Antitone rows) {β θ : ℝ} (hβ : 0 < β) :
    binaryColorSchurFactor d v (binaryShiftedPartition rows) β θ =
      ∏ i, ∏ c ∈ Finset.range (rows i),
        binaryComplexQuantum (binaryVerticalPoint β θ) (binaryHookContent i c) /
          binaryComplexQuantum (binaryVerticalPoint β θ) (binaryHookLength rows i c) := by
  have hre : (binaryVerticalPoint β θ).re = β := by simp [binaryVerticalPoint, Complex.mul_re]
  have hz : 0 < (binaryVerticalPoint β θ).re := by rwa [hre]
  exact binaryColorSchurFactor_eq_hookContent hrows (fun h ↦ by simp [h] at hz)
    (fun _ ht ↦ binaryComplexQuantum_ne_zero hz ht)

/-- The hook-content identity extends to the zero-tilt contour at
every point with nonvanishing normalized hook denominators. -/
theorem binaryColorSchurFactor_eq_hookContent_closed {d v : ℕ}
    {rows : Fin (d-v+1) → ℕ} (hrows : Antitone rows) {β θ : ℝ} (hβ : 0 ≤ β)
    (hden : ∀ i, ∀ c ∈ Finset.range (rows i),
      binaryComplexQuantum (binaryVerticalPoint β θ) (binaryHookLength rows i c) ≠ 0) :
    binaryColorSchurFactor d v (binaryShiftedPartition rows) β θ =
      ∏ i, ∏ c ∈ Finset.range (rows i),
        binaryComplexQuantum (binaryVerticalPoint β θ) (binaryHookContent i c) /
          binaryComplexQuantum (binaryVerticalPoint β θ) (binaryHookLength rows i c) := by
  let G (b : ℝ) := binaryColorSchurFactor d v (binaryShiftedPartition rows) b θ
  let P (b : ℝ) := ∏ i, ∏ c ∈ Finset.range (rows i),
    binaryComplexQuantum (binaryVerticalPoint b θ) (binaryHookContent i c) /
      binaryComplexQuantum (binaryVerticalPoint b θ) (binaryHookLength rows i c)
  have hG : Continuous G := by
    simp only [G, binaryColorSchurFactor, binaryColorContourAlphabet_eq_centeredGeometric]
    apply continuous_schurBranchValue_on
    intro i
    unfold centeredGeometricAlphabet binaryVerticalPoint
    fun_prop
  have hQ (t : ℕ) : Continuous (fun b : ℝ ↦ binaryComplexQuantum (binaryVerticalPoint b θ) t) := by
    have hS : Continuous normalizedSinh :=
      continuous_iff_continuousAt.mpr fun z ↦ (analyticAt_normalizedSinh z).continuousAt
    unfold binaryComplexQuantum binaryVerticalPoint
    fun_prop
  have hP : ContinuousAt P β := by
    unfold P
    apply tendsto_finsetProd
    intro i _
    apply tendsto_finsetProd
    intro c hc
    exact ((hQ (binaryHookContent i c)).continuousAt.div
      (hQ (binaryHookLength rows i c)).continuousAt (hden i c hc)).tendsto
  let f (t : ℝ) := β+t
  have hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 β) := by
    have ht : Tendsto f (𝓝 (0 : ℝ)) (𝓝 β) := by
      have hc : Continuous f := by unfold f; fun_prop
      simpa only [f, add_zero] using (hc.continuousAt (x := 0)).tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  have he : G ∘ f =ᶠ[𝓝[>] (0 : ℝ)] P ∘ f := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact binaryColorSchurFactor_eq_hookContent_positiveTilt hrows (add_pos_of_nonneg_of_pos hβ ht)
  exact tendsto_nhds_unique (hG.continuousAt.tendsto.comp hf) ((hP.tendsto.comp hf).congr' he.symm)

theorem binaryComplexQuantum_ofReal {β : ℝ} {t : ℕ} (ht : 0 < t) :
    binaryComplexQuantum (β : ℂ) t = (binaryQuantum β t : ℂ) := by
  by_cases hβ : β = 0
  · simp [hβ]
  have hβ' : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
  rw [binaryQuantum_eq_sinh hβ]
  push_cast
  have h := binaryComplexQuantum_mul_eq_sinh hβ' ht
  apply (eq_div_iff hβ').2
  rw [mul_comm, h]
  congr 2
  ring

theorem binaryColorSchurFactor_eq_real_hookContent {d v : ℕ}
    {rows : Fin (d-v+1) → ℕ} (hrows : Antitone rows) {β : ℝ} (hβ : 0 ≤ β) :
    binaryColorSchurFactor d v (binaryShiftedPartition rows) β 0 =
      (↑(∏ i, ∏ c ∈ Finset.range (rows i),
        binaryQuantum β (binaryHookContent i c) / binaryQuantum β (binaryHookLength rows i c)) : ℂ) := by
  have he : binaryVerticalPoint β 0 = (β : ℂ) := by simp [binaryVerticalPoint]
  have hden (i : Fin (d-v+1)) (c : ℕ) (hc : c ∈ Finset.range (rows i)) :
      binaryComplexQuantum (binaryVerticalPoint β 0) (binaryHookLength rows i c) ≠ 0 := by
    have hH := binaryHookLength_pos (Finset.mem_range.mp hc)
    rw [he, binaryComplexQuantum_ofReal hH]
    exact_mod_cast (binaryQuantum_pos (θ := β) (by exact_mod_cast hH)).ne'
  rw [binaryColorSchurFactor_eq_hookContent_closed hrows hβ hden]
  push_cast
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun c hc ↦ ?_
  rw [he, binaryComplexQuantum_ofReal (by unfold binaryHookContent; omega),
    binaryComplexQuantum_ofReal (binaryHookLength_pos (Finset.mem_range.mp hc))]

theorem binaryColorSchurFactor_of_cauchy_shape {d v n : ℕ} {l : Fin (d-v+1) → ℕ}
    (hl : l ∈ StrictExponents (d-v+1) (n+∑ i, weightStaircase (d-v+1) i))
    {β θ : ℝ} (hβ : 0 < β) :
    binaryColorSchurFactor d v l β θ =
      ∏ i, ∏ c ∈ Finset.range (binaryUnshiftPartition l i),
        binaryComplexQuantum (binaryVerticalPoint β θ) (binaryHookContent i c) /
          binaryComplexQuantum (binaryVerticalPoint β θ) (binaryHookLength (binaryUnshiftPartition l) i c) := by
  have hAnti := (Finset.mem_filter.mp hl).2
  have he := binaryColorSchurFactor_eq_hookContent_positiveTilt
    (binaryUnshiftPartition_antitone hAnti) (θ := θ) hβ
  simpa only [binaryShiftedPartition_unshift hAnti] using he

theorem binaryComplexGaussianFactor_eq_real_gaussian {β : ℝ} (hβ : 0 ≤ β) (d n : ℕ) :
    binaryComplexGaussianFactor d n (β : ℂ) = (gaussianFactor β d n : ℂ) := by
  have hden (j : ℕ) (_ : j ∈ Finset.range n) :
      normalizedSinh ((((j : ℝ)+1 : ℝ) : ℂ)*(β : ℂ)/2) ≠ 0 := by
    have hq : binaryComplexQuantum (β : ℂ) (j+1) ≠ 0 := by
      rw [binaryComplexQuantum_ofReal (Nat.succ_pos j)]
      exact_mod_cast (binaryQuantum_pos (θ := β) (x := ((j+1 : ℕ) : ℝ)) (by positivity)).ne'
    unfold binaryComplexQuantum at hq
    push_cast at hq
    intro h
    push_cast at h
    exact hq (by rw [h, mul_zero])
  rw [binaryComplexGaussianFactor_eq_normalizedSinhProduct_closed (by simpa only [Complex.ofReal_re] using hβ) d n hden]
  unfold binaryNormalizedSinhProduct gaussianFactor
  push_cast
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hNum := binaryComplexQuantum_ofReal (β := β) (t := d+j+1) (Nat.succ_pos (d+j))
  have hDen := binaryComplexQuantum_ofReal (β := β) (t := j+1) (Nat.succ_pos j)
  unfold binaryComplexQuantum at hNum hDen
  push_cast at hNum hDen
  rw [hNum,hDen]

theorem binary_completeWeight_eq_real_gaussian_zero_included {β : ℝ} (hβ : 0 ≤ β) (d n : ℕ) :
    completeWeight (complexInnerWeight (d := d) (binaryHeadOnContour β 0)) n =
      (gaussianFactor β d n : ℂ) := by
  rw [← binaryComplexGaussianFactor_eq_contour, Complex.ofReal_zero, zero_mul, add_zero]
  exact binaryComplexGaussianFactor_eq_real_gaussian hβ d n

abbrev binaryGroupedCells {d : ℕ} (l : binaryPositiveColorExponents d) :=
  Σ v : Fin d, Σ i : Fin (d-v.succ.val+1), Fin (binaryUnshiftPartition (l v) i)

noncomputable def binaryGroupedCellShift {d : ℕ} {l : binaryPositiveColorExponents d}
    (s : binaryGroupedCells l) : ℝ :=
  (s.1.succ.val : ℝ)-1+s.2.1.val-s.2.2.val

noncomputable def binaryGroupedCellHook {d : ℕ} {l : binaryPositiveColorExponents d}
    (s : binaryGroupedCells l) : ℝ :=
  binaryHookLength (binaryUnshiftPartition (l s.1)) s.2.1 s.2.2.val

theorem binaryGroupedCellHook_pos {d : ℕ} {l : binaryPositiveColorExponents d}
    (s : binaryGroupedCells l) : 0 < binaryGroupedCellHook s := by
  unfold binaryGroupedCellHook
  exact_mod_cast binaryHookLength_pos s.2.2.isLt

/-- The actual grouped real contour value is precisely the zero-color
Gaussian factor times the product over its genuine hook cells. -/
theorem binaryGroupedHeadFactor_eq_binaryHookProduct {d : ℕ} {m : Fin (d+1) → ℕ}
    {l : binaryPositiveColorExponents d} (hl : l ∈ binaryCauchyShapes m) {β : ℝ} (hβ : 0 ≤ β) :
    binaryGroupedHeadFactor (binaryHeadOnContour β 0) m l =
      (binaryHookProduct β d (m 0)
        (binaryGroupedCellShift (l := l)) (binaryGroupedCellHook (l := l)) : ℂ) := by
  unfold binaryGroupedHeadFactor binaryHookProduct
  push_cast
  rw [binary_completeWeight_eq_real_gaussian_zero_included hβ]
  congr 1
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hAnti := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hl v)).2
  have he := binaryColorSchurFactor_eq_real_hookContent (d := d) (v := v.succ.val)
    (binaryUnshiftPartition_antitone hAnti) hβ
  rw [binaryShiftedPartition_unshift hAnti] at he
  change binaryColorSchurFactor d v.succ.val (l v) β 0 = _
  rw [he, Fintype.prod_sigma]
  push_cast
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcontent (c : ℕ) : (binaryHookContent i c : ℝ) =
      (d : ℝ)-((v.succ.val : ℝ)-1+i.val-c) := by
    unfold binaryHookContent weightStaircase
    have hv' : v.succ.val ≤ d := Nat.le_of_lt_succ v.succ.isLt
    have hi' : i.val ≤ d-v.succ.val := Nat.le_of_lt_succ i.isLt
    rw [Nat.add_sub_cancel]
    push_cast [Nat.cast_sub hv', Nat.cast_sub hi']
    ring
  simp only [binaryGroupedCellShift,binaryGroupedCellHook]
  simp_rw [← hcontent]
  exact (Fin.prod_univ_eq_prod_range (fun c ↦
    (binaryQuantum β (binaryHookContent i c) : ℂ) /
      (binaryQuantum β (binaryHookLength (binaryUnshiftPartition (l v)) i c) : ℂ)) _).symm

end Foulkes.FixedScale
