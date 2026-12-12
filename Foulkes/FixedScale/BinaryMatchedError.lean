import Foulkes.FixedScale.BinaryComplexDifference
import Foulkes.FixedScale.BinaryComplexStrip

open Set Filter Topology MeasureTheory
open scoped BigOperators

namespace Foulkes.FixedScale

noncomputable def binaryCommonDisplacement {K : ℕ} {m : Fin K → ℕ} {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) : ℝ :=
  ∑ s : BinaryCommonCells rows, (((binaryCommonRowMajor hrows s).val : ℝ)-binaryCommonCellShift s)

theorem binaryCommonCellShift_abs_le_tail {K i j : ℕ} {m : Fin K → ℕ}
    (hm : m ∈ binarySmallCountSet K i j) {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    (s : BinaryCommonCells rows) : |binaryCommonCellShift s| ≤ K := by
  let v := s.1
  let r := s.2.1
  let c := s.2.2
  have hweight := (Finset.mem_filter.mp hm).2
  have hpart := binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows v)
  have hm₀ : 0 < m v := by
    have h : rows v r ≤ ∑ i, rows v i :=
      Finset.single_le_sum (f := rows v) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    rw [hpart.1] at h
    exact ((Nat.zero_le _).trans_lt c.isLt).trans_le h
  have hr : r.val < m v := by
    by_contra! hr
    have he := binaryPartition_row_eq_zero_of_size hpart.2 hpart.1 r hr
    have h : c.val < rows v r := c.isLt
    omega
  have hc : c.val < m v := by
    have h : rows v r ≤ ∑ i, rows v i :=
      Finset.single_le_sum (f := rows v) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    rw [hpart.1] at h
    exact c.isLt.trans_le h
  have hvK : v.val+m v ≤ K := by
    have hmul := Nat.le_mul_of_pos_right v.val hm₀
    have hterm : (v.val+1)*m v ≤ binaryWeightedCounts m := by
      unfold binaryWeightedCounts
      exact Finset.single_le_sum (f := fun v ↦ (v.val+1)*m v) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    rw [Nat.add_mul,one_mul] at hterm
    omega
  have hvK' : (v.val : ℝ)+m v ≤ K := by exact_mod_cast hvK
  have hr' : (r.val : ℝ) ≤ m v := by exact_mod_cast hr.le
  have hc' : (c.val : ℝ) ≤ m v := by exact_mod_cast hc.le
  change |(v.val : ℝ)+r.val-c.val| ≤ K
  exact abs_le.mpr ⟨by linarith only [hc',hvK',show (0 : ℝ) ≤ v.val by positivity,
    show (0 : ℝ) ≤ r.val by positivity],
      by linarith only [hr',hvK',show (0 : ℝ) ≤ c.val by positivity]⟩

theorem binaryCommonDisplacement_nonneg {K i j : ℕ} (hK : 0 < K) {m : Fin K → ℕ}
    (hm : m ∈ binarySmallCountSet K i j) {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    (hlong : 9*K ≤ 10*(∑ v, m v)) : 0 ≤ binaryCommonDisplacement hrows := by
  unfold binaryCommonDisplacement
  exact Finset.sum_nonneg fun s _ ↦
    sub_nonneg.mpr (binaryCommonRowMajor_shift_le hK hm hrows hlong s).1

private theorem binaryCommonLocalLogRatio_eq_matched_sum {K a b : ℕ}
    {m : Fin K → ℕ} {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m) (z : ℂ) :
    binaryCommonLocalLogRatio a b m rows z =
      ∑ s : BinaryCommonCells rows,
        (binaryLocalShiftLog z a b (-((binaryCommonRowMajor hrows s).val : ℝ)) -
          binaryLocalShiftLog z a b (-binaryCommonCellShift s)) := by
  unfold binaryCommonLocalLogRatio
  rw [Finset.sum_sub_distrib,← Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ binaryLocalShiftLog z a b (-(j : ℝ)))]
  rw [Equiv.sum_comp (binaryCommonRowMajor hrows)
    (fun t ↦ binaryLocalShiftLog z a b (-(t.val : ℝ)))]

private theorem hasDerivAt_binaryLocalShiftLog_inner {β θ a b K x : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hK : K ≤ a/2) (hβ : 0 ≤ β)
    (hθ : (b+K)*|θ| < 2) (hx : |x| ≤ K) :
    HasDerivAt (binaryLocalShiftLog (binaryVerticalPoint β θ) a b)
      (binaryLocalShiftLogDeriv (binaryVerticalPoint β θ) a b x) x := by
  have hX := abs_le.mp hx
  have hpₐ : 0 < a+x := by linarith only [hX.1,hK,ha]
  have hpᵦ : 0 < b+x := by linarith only [hpₐ,hab]
  apply hasDerivAt_binaryLocalShiftLog hpₐ hpᵦ
  all_goals
    apply normalizedSinh_mem_slitPlane_half_strip
    · simp [binaryVerticalPoint,Complex.mul_re,Complex.mul_im]
      positivity
    · have hbound (c : ℝ) (hc₀ : 0 < c+x) (hc : c ≤ b) :
          |((((c+x : ℝ) : ℂ)*binaryVerticalPoint β θ/2)).im| < 1 := by
        have he : ((((c+x : ℝ) : ℂ)*binaryVerticalPoint β θ/2)).im = (c+x)*θ/2 := by
          simp [binaryVerticalPoint,Complex.mul_re,Complex.mul_im]
        have hm := mul_le_mul_of_nonneg_right (show c+x ≤ b+K by linarith only [hc,hX.2])
          (abs_nonneg θ)
        rw [he,abs_div,abs_mul,abs_of_pos hc₀,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [hm,hθ]
      first | exact hbound a hpₐ hab | exact hbound b hpᵦ le_rfl

/-- The complex log ratio preserves the full slot displacement on the
inner arc, including the regime where the scaled real tilt is unbounded. -/
theorem binaryCommonLocalLogRatio_relative :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ {K a b i j : ℕ}, 0 < K → 2*K ≤ a → a ≤ b →
      ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m),
        9*K ≤ 10*(∑ v, m v) → ∀ {β θ : ℝ}, 0 ≤ β →
        ((b : ℝ)+K)*|θ| ≤ η → C*(β*K+((b : ℝ)+K)*|θ|) ≤ 1 →
        ‖binaryCommonLocalLogRatio a b m rows (binaryVerticalPoint β θ) -
          ((binaryReferenceSlope β a b*binaryCommonDisplacement hrows : ℝ) : ℂ)‖ ≤
          (6*((K : ℝ)/a)+8*C*(β*K+((b : ℝ)+K)*|θ|))*
            binaryReferenceSlope β a b*binaryCommonDisplacement hrows := by
  obtain ⟨η₀,C,hη₀,hC,hSlope⟩ := binaryLocalShiftLogDeriv_relative_strip
  let η := min η₀ 1
  refine ⟨η,C,lt_min hη₀ (by norm_num),hC,?_⟩
  intro K a b i j hK ha hab m hm rows hrows hlong β θ hβ hθ hsmall
  let z := binaryVerticalPoint β θ
  let δ := binaryReferenceSlope β a b
  let T (s : BinaryCommonCells rows) : ℝ := -((binaryCommonRowMajor hrows s).val : ℝ)
  let S (s : BinaryCommonCells rows) : ℝ := -binaryCommonCellShift s
  have hts (s : BinaryCommonCells rows) : T s ≤ S s :=
    neg_le_neg (binaryCommonRowMajor_shift_le hK hm hrows hlong s).1
  have hweight := (Finset.mem_filter.mp hm).2
  have hl : (∑ v, m v) ≤ K := (binaryWeightedCounts_ge_total m).trans (by omega)
  have hxBound (s : BinaryCommonCells rows) (x : ℝ) (hx : x ∈ Icc (T s) (S s)) :
      |x| ≤ (K : ℝ) := by
    have hslot : (((binaryCommonRowMajor hrows s).val : ℝ)) ≤ K := by
      exact_mod_cast (binaryCommonRowMajor hrows s).isLt.le.trans hl
    have hcell := abs_le.mp (binaryCommonCellShift_abs_le_tail hm hrows s)
    exact abs_le.mpr ⟨by dsimp [T] at hx; linarith only [hx.1,hslot],
      by dsimp [S] at hx; linarith only [hx.2,hcell.1]⟩
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have ha' : (K : ℝ) ≤ (a : ℝ)/2 := by
    have ha'' : (2 : ℝ)*K ≤ a := by exact_mod_cast ha
    linarith only [ha'']
  have ha₀ : 0 < (a : ℝ) := by
    have hK' : (0 : ℝ) < K := by exact_mod_cast hK
    linarith only [ha',hK']
  have hasLog (s : BinaryCommonCells rows) (x : ℝ) (hx : x ∈ Icc (T s) (S s)) :
      HasDerivAt (binaryLocalShiftLog z a b) (binaryLocalShiftLogDeriv z a b x) x :=
    hasDerivAt_binaryLocalShiftLog_inner ha₀ hab' ha' hβ
      ((hθ.trans (min_le_right _ _)).trans_lt (by norm_num)) (hxBound s x hx)
  have hbound (s : BinaryCommonCells rows) (x : ℝ) (hx : x ∈ Icc (T s) (S s)) :=
    hSlope ha₀ hab' hβ (by positivity : (0 : ℝ) ≤ K) ha' (le_rfl : (b : ℝ)+K ≤ (b : ℝ)+K)
      (hxBound s x hx) (hθ.trans (min_le_left _ _)) hsmall
  have h := binaryLocalMatchedLog_relative (δ := δ) (t := T) (s := S) hts hasLog hbound
  rw [binaryCommonLocalLogRatio_eq_matched_sum hrows]
  have hJ : (∑ s, (S s-T s)) = binaryCommonDisplacement hrows := by
    unfold binaryCommonDisplacement
    exact Finset.sum_congr rfl (fun s _ ↦ by dsimp [S,T]; ring)
  rwa [hJ] at h

/-- Even in the absence of an ordered matching the common products
have logarithmic ratio of order the slope times the square of the tail size. -/
theorem binaryCommonLocalLogRatio_norm_le :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ {K a b i j : ℕ}, 0 < K → 2*K ≤ a → a ≤ b →
      ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ {rows : BinarySmallShapes K}, rows ∈ binarySmallShapeSet m →
      ∀ {β θ : ℝ}, 0 ≤ β →
        ((b : ℝ)+K)*|θ| ≤ η → C*(β*K+((b : ℝ)+K)*|θ|) ≤ 1 →
        ‖binaryCommonLocalLogRatio a b m rows (binaryVerticalPoint β θ)‖ ≤
          2*(1+6*((K : ℝ)/a)+8*C*(β*K+((b : ℝ)+K)*|θ|))*
            binaryReferenceSlope β a b*(K : ℝ)^2 := by
  obtain ⟨η₀,C,hη₀,hC,hSlope⟩ := binaryLocalShiftLogDeriv_relative_strip
  let η := min η₀ 1
  refine ⟨η,C,lt_min hη₀ (by norm_num),hC,?_⟩
  intro K a b i j hK ha hab m hm rows hrows β θ hβ hθ hsmall
  let z := binaryVerticalPoint β θ
  let δ := binaryReferenceSlope β a b
  let ε := 6*((K : ℝ)/a)+8*C*(β*K+((b : ℝ)+K)*|θ|)
  let T (s : BinaryCommonCells rows) : ℝ := -((binaryCommonRowMajor hrows s).val : ℝ)
  let S (s : BinaryCommonCells rows) : ℝ := -binaryCommonCellShift s
  have ha₀ : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have ha' : (K : ℝ) ≤ (a : ℝ)/2 := by
    have hh : (2 : ℝ)*K ≤ a := by exact_mod_cast ha
    linarith only [hh]
  have hw := (Finset.mem_filter.mp hm).2
  have hl : ∑ v, m v ≤ K := (binaryWeightedCounts_ge_total m).trans (by omega)
  have hT (s : BinaryCommonCells rows) : |T s| ≤ (K : ℝ) := by
    simp only [T,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
    exact_mod_cast (binaryCommonRowMajor hrows s).isLt.le.trans hl
  have hS (s : BinaryCommonCells rows) : |S s| ≤ (K : ℝ) := by
    simpa only [S,abs_neg] using binaryCommonCellShift_abs_le_tail hm hrows s
  have hδ : 0 ≤ δ := by
    unfold δ binaryReferenceSlope
    apply intervalIntegral.integral_nonneg hab'
    intro x hx
    exact (binaryRealKernel_pos hβ (ha₀.trans_le hx.1)).le
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hder (x : ℝ) (hx : x ∈ Icc (-(K : ℝ)) K) :
      HasDerivAt (binaryLocalShiftLog z a b) (binaryLocalShiftLogDeriv z a b x) x :=
    hasDerivAt_binaryLocalShiftLog_inner ha₀ hab' ha' hβ
      ((hθ.trans (min_le_right _ _)).trans_lt (by norm_num)) (abs_le.mpr hx)
  have hbound (x : ℝ) (hx : x ∈ Icc (-(K : ℝ)) K) :
      ‖binaryLocalShiftLogDeriv z a b x‖ ≤ (1+ε)*δ := by
    have h := hSlope ha₀ hab' hβ (by positivity : (0 : ℝ) ≤ K) ha'
      (le_rfl : (b : ℝ)+K ≤ (b : ℝ)+K) (abs_le.mpr hx) (hθ.trans (min_le_left _ _)) hsmall
    rw [show binaryLocalShiftLogDeriv z a b x =
      binaryLocalShiftLogDeriv z a b x+(δ : ℂ)-(δ : ℂ) by ring]
    calc
      _ ≤ ‖binaryLocalShiftLogDeriv z a b x+(δ : ℂ)‖+‖(δ : ℂ)‖ := norm_sub_le _ _
      _ ≤ (1+ε)*δ := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hδ]
        linarith only [h]
  have hterm (s : BinaryCommonCells rows) :
      ‖binaryLocalShiftLog z a b (T s)-binaryLocalShiftLog z a b (S s)‖ ≤
        (1+ε)*δ*(2*K) := by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hder x hx).hasDerivWithinAt) hbound (convex_Icc (-(K : ℝ)) K)
      (show S s ∈ Icc (-(K : ℝ)) K from abs_le.mp (hS s))
      (show T s ∈ Icc (-(K : ℝ)) K from abs_le.mp (hT s))
    refine hmv.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (abs_sub _ _).trans (by linarith only [hT s,hS s])
  rw [binaryCommonLocalLogRatio_eq_matched_sum hrows]
  change ‖∑ s, (binaryLocalShiftLog z a b (T s)-binaryLocalShiftLog z a b (S s))‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : BinaryCommonCells rows, (1+ε)*δ*(2*(K : ℝ)) :=
      Finset.sum_le_sum (fun s _ ↦ hterm s)
    _ = ((∑ v, m v : ℕ) : ℝ)*((1+ε)*δ*(2*(K : ℝ))) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        Fintype.card_congr (binaryCommonRowMajor hrows),Fintype.card_fin]
    _ ≤ (K : ℝ)*((1+ε)*δ*(2*(K : ℝ))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)
    _ = _ := by dsimp [δ,ε]; ring

/-- A multiplicative error in a positive log-ratio changes the factor
\(1-e^{-W}\) by at most the same relative error. -/
theorem binary_exp_difference_relative {W : ℂ} {T ε : ℝ} (hT : 0 ≤ T)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/2) (h : ‖W-(T : ℂ)‖ ≤ ε*T) :
    ‖(1-Complex.exp (-W))-((1-Real.exp (-T) : ℝ) : ℂ)‖ ≤ ε*(1-Real.exp (-T)) := by
  let E := -(W-(T : ℂ))
  have hE : ‖E‖ ≤ ε*T := by simpa only [E,norm_neg] using h
  have he : -W = -(T : ℂ)+E := by dsimp [E]; ring
  have hs : ‖Complex.exp E-1‖ ≤ ‖E‖*Real.exp ‖E‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp E 1
  have hn : ‖Complex.exp E-1‖ ≤ (ε*T)*Real.exp (ε*T) :=
    hs.trans (mul_le_mul hE (Real.exp_le_exp.mpr hE) (Real.exp_pos _).le (mul_nonneg hε hT))
  have ht : T*Real.exp (-T/2) ≤ 1-Real.exp (-T) := by
    have hh := Real.sinh_sub_id_strictMono.monotone (show (0 : ℝ) ≤ T/2 by positivity)
    simp only [Real.sinh_zero,sub_self,sub_nonneg] at hh
    have heq : (2*Real.sinh (T/2))*Real.exp (-T/2)=1-Real.exp (-T) := by
      rw [Real.sinh_eq,show 2*((Real.exp (T/2)-Real.exp (-(T/2)))/2) =
        Real.exp (T/2)-Real.exp (-(T/2)) by ring,sub_mul,← Real.exp_add,← Real.exp_add]
      rw [show T/2+(-T/2)=0 by ring,show -(T/2)+(-T/2)=-T by ring,Real.exp_zero]
    rw [← heq]
    exact mul_le_mul_of_nonneg_right (by linarith only [hh]) (Real.exp_pos _).le
  have hprod : Real.exp (-T)*Real.exp (ε*T) ≤ Real.exp (-T/2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      have hh := mul_le_mul_of_nonneg_right hε₁ hT
      linarith only [hh])
  rw [he,Complex.exp_add,Complex.ofReal_sub,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_one]
  have hr : (1 : ℂ)-Complex.exp (-(T : ℂ))*Complex.exp E-(1-Complex.exp (-(T : ℂ))) =
      -(Complex.exp (-(T : ℂ))*(Complex.exp E-1)) := by ring
  rw [hr,norm_neg,norm_mul,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re]
  calc
    _ ≤ Real.exp (-T)*((ε*T)*Real.exp (ε*T)) :=
      mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le
    _ = ε*T*(Real.exp (-T)*Real.exp (ε*T)) := by ring
    _ ≤ ε*T*Real.exp (-T/2) := mul_le_mul_of_nonneg_left hprod (mul_nonneg hε hT)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht hε

noncomputable def binaryCommonHeadValue {K : ℕ} (d n : ℕ) (m : Fin K → ℕ)
    (rows : BinarySmallShapes K) (β θ : ℝ) : ℂ :=
  binaryGroupedHeadFactor (binaryHeadOnContour β θ)
    (binaryExtendCounts d n m) (binaryExtendShapes d rows)

theorem binaryCommonHeadValue_eq_mul_exp_ratio_inner {K a b i j : ℕ} (ha : 2*K ≤ a)
    (ha₀ : 0 < a) (hab : a ≤ b) {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j)
    {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    {β θ : ℝ} (hβ : 0 ≤ β) (hθ : ((b : ℝ)+K)*|θ| < 2) :
    binaryCommonHeadValue a b m rows β θ =
      binaryCommonHeadValue b a m rows β θ *
        Complex.exp (binaryCommonLocalLogRatio a b m rows (binaryVerticalPoint β θ)) := by
  have hw := (Finset.mem_filter.mp hm).2
  have hl : (∑ v, m v) ≤ K := (binaryWeightedCounts_ge_total m).trans (by omega)
  have hla : (∑ v, m v) ≤ a := hl.trans (by omega)
  let T (t : ℝ) := binaryCommonHeadValue a b m rows t θ
  let F (t : ℝ) := binaryCommonHeadValue b a m rows t θ
  let W (t : ℝ) := binaryCommonLocalLogRatio a b m rows (binaryVerticalPoint t θ)
  have hT : Continuous T := continuous_binaryGroupedHeadFactor_tilt _ _ _
  have hF : Continuous F := continuous_binaryGroupedHeadFactor_tilt _ _ _
  have hp (q b' : ℝ) (hq : |q| ≤ K) (hba : (a : ℝ) ≤ b') (hbb : b' ≤ b) :
      ContinuousAt (fun t ↦ binaryLocalQuantumLog (binaryVerticalPoint t θ) ((b'+q : ℝ) : ℂ)) β := by
    have hqa := abs_le.mp hq
    have ha' : (2 : ℝ)*K ≤ a := by exact_mod_cast ha
    have ha'' : (0 : ℝ) < a := by exact_mod_cast ha₀
    have hpos : 0 < b'+q := by linarith only [ha',ha'',hba,hqa.1]
    let w (t : ℝ) : ℂ := (((b'+q : ℝ) : ℂ)*binaryVerticalPoint t θ/2)
    have ha₁ : 0 ≤ (w β).re := by
      simp [w,binaryVerticalPoint,Complex.mul_re,Complex.mul_im]
      positivity
    have ha₂ : |(w β).im| < 1 := by
      simp only [w,binaryVerticalPoint,show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl,
        Complex.div_ofReal_im,Complex.mul_im,Complex.add_im,
        Complex.ofReal_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,zero_mul,mul_zero,
        mul_one,zero_add,add_zero]
      rw [abs_div,abs_mul,abs_of_pos hpos,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h := mul_le_mul_of_nonneg_right (show b'+q ≤ (b : ℝ)+K by linarith only [hbb,hqa.2])
        (abs_nonneg θ)
      linarith only [h,hθ]
    have hw : Continuous w := by dsimp [w,binaryVerticalPoint]; fun_prop
    have hh : ContinuousAt logNormalizedSinh (w β) :=
      ((analyticAt_normalizedSinh (w β)).clog (normalizedSinh_mem_slitPlane_half_strip ha₁ ha₂)).continuousAt
    exact continuousAt_const.add (hh.comp' (f := w) (x := β) hw.continuousAt)
  have hShift (q : ℝ) (hq : |q| ≤ K) :
      ContinuousAt (fun t ↦ binaryLocalShiftLog (binaryVerticalPoint t θ) a b q) β :=
    (hp q b hq (by exact_mod_cast hab) le_rfl).sub (hp q a hq le_rfl (by exact_mod_cast hab))
  have hW : ContinuousAt W β := by
    unfold W binaryCommonLocalLogRatio
    apply ContinuousAt.sub
    · apply tendsto_finsetSum
      intro h hh
      apply hShift
      rw [abs_neg,abs_of_nonneg (by positivity : (0 : ℝ) ≤ h)]
      exact_mod_cast (Finset.mem_range.mp hh).le.trans hl
    · apply tendsto_finsetSum
      intro s _
      apply hShift
      rw [abs_neg]
      exact binaryCommonCellShift_abs_le_tail hm hrows s
  let f (t : ℝ) := β+t
  have hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 β) := by
    have ht : Tendsto f (𝓝 (0 : ℝ)) (𝓝 β) := by
      have hc : Continuous f := by unfold f; fun_prop
      simpa only [f,add_zero] using (hc.continuousAt (x := 0)).tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  have he : T ∘ f =ᶠ[𝓝[>] (0 : ℝ)] (fun t ↦ F t*Complex.exp (W t)) ∘ f := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : 0 < f t := add_pos_of_nonneg_of_pos hβ ht
    have hre : 0 < (binaryVerticalPoint (f t) θ).re := by
      simpa [binaryVerticalPoint,Complex.mul_re] using ht₀
    change binaryCommonHeadValue a b m rows (f t) θ =
      binaryCommonHeadValue b a m rows (f t) θ*Complex.exp (W (f t))
    unfold binaryCommonHeadValue W
    rw [binaryCommonGroupedHeadFactor_eq_complexHookProduct ha hrows ht₀,
      binaryCommonGroupedHeadFactor_eq_complexHookProduct (ha.trans hab) hrows ht₀]
    exact binaryCommonComplexHookProduct_eq_mul_exp_ratio ha hab m rows hla hre
  have hfexp : ContinuousAt (fun t ↦ F t * Complex.exp (W t)) β :=
    hF.continuousAt.mul (Complex.continuous_exp.continuousAt.comp' hW)
  exact tendsto_nhds_unique (hT.continuousAt.tendsto.comp hf) ((hfexp.tendsto.comp hf).congr' he.symm)

/-- The true difference of the matched binary contour terms has the
real first-order multiplier with a uniform relative error on the inner arc. -/
theorem binaryCommonHeadValue_relative_difference :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ {K a b i j : ℕ}, 0 < K → 2*K ≤ a → a ≤ b →
      ∀ {m : Fin K → ℕ}, m ∈ binarySmallCountSet K i j →
      ∀ {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m),
        9*K ≤ 10*(∑ v, m v) → ∀ {β θ : ℝ}, 0 ≤ β →
        ((b : ℝ)+K)*|θ| ≤ η → C*(β*K+((b : ℝ)+K)*|θ|) ≤ 1 →
        let ε := 6*((K : ℝ)/a)+8*C*(β*K+((b : ℝ)+K)*|θ|)
        let T := binaryReferenceSlope β a b*binaryCommonDisplacement hrows
        ε ≤ 1/2 →
        ‖(binaryCommonHeadValue a b m rows β θ-binaryCommonHeadValue b a m rows β θ) -
          binaryCommonHeadValue a b m rows β θ*((1-Real.exp (-T) : ℝ) : ℂ)‖ ≤
          ε*‖binaryCommonHeadValue a b m rows β θ‖*(1-Real.exp (-T)) := by
  obtain ⟨η₀,C,hη₀,hC,h⟩ := binaryCommonLocalLogRatio_relative
  let η := min η₀ 1
  refine ⟨η,C,lt_min hη₀ (by norm_num),hC,?_⟩
  intro K a b i j hK ha hab m hm rows hrows hlong β θ hβ hθ hsmall ε T hε
  have hQ := binaryCommonHeadValue_eq_mul_exp_ratio_inner ha (by omega) hab hm hrows hβ
    ((hθ.trans (min_le_right _ _)).trans_lt (by norm_num : (1 : ℝ) < 2))
  let W := binaryCommonLocalLogRatio a b m rows (binaryVerticalPoint β θ)
  let Q := binaryCommonHeadValue a b m rows β θ
  let F := binaryCommonHeadValue b a m rows β θ
  change Q = F*Complex.exp W at hQ
  have hD : Q-F = Q*(1-Complex.exp (-W)) := by
    rw [hQ,Complex.exp_neg]
    have hE := Complex.exp_ne_zero W
    field_simp
  have hδ : 0 ≤ binaryReferenceSlope β a b := by
    apply intervalIntegral.integral_nonneg (by exact_mod_cast hab)
    intro x hx
    exact (binaryRealKernel_pos hβ ((by exact_mod_cast (show 0 < a by omega) : (0 : ℝ) < a).trans_le hx.1)).le
  have hT : 0 ≤ T := mul_nonneg hδ (binaryCommonDisplacement_nonneg hK hm hrows hlong)
  have hε₀ : 0 ≤ ε := by dsimp [ε]; positivity
  have hh := h hK ha hab hm hrows hlong hβ (hθ.trans (min_le_left _ _)) hsmall
  have hrel := binary_exp_difference_relative hT hε₀ hε (by simpa only [W,T,ε,mul_assoc] using hh)
  change ‖(Q-F)-Q*((1-Real.exp (-T) : ℝ) : ℂ)‖ ≤ _
  rw [hD,← mul_sub,norm_mul]
  exact (mul_le_mul_of_nonneg_left hrel (norm_nonneg Q)).trans_eq (by ring)

end Foulkes.FixedScale
