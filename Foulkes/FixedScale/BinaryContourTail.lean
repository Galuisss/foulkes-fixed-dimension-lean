import Foulkes.FixedScale.BinaryContourUnit
import Foulkes.FixedScale.BinaryTermWeights
import Foulkes.FixedScale.BinarySaddleCalibration

open scoped BigOperators
open MeasureTheory

namespace Foulkes.FixedScale

/-- The reference weight loses at most a fixed power of the binary
dimension, uniformly at the selected tilt. -/
theorem binaryReferenceSlope_inverse_nat_pow {a b q : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 2*a)
    {β : ℝ} (hβ : 0 ≤ β) (hscale : β*(b : ℝ) ≤ (q : ℝ)*Real.log a) :
    1/(4*(a : ℝ)^(q+2)) ≤ binaryReferenceSlope β a b := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast ha.trans hab
  have hg : 1 ≤ (b : ℝ)-a := by
    have h : (a : ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
    linarith only [h]
  have hba : (a : ℝ) ≤ b := by exact_mod_cast hab.le
  have hB : (b : ℝ) ≤ 2*a := by exact_mod_cast hb
  have hE : Real.exp (β*(b : ℝ)) ≤ (a : ℝ)^q := by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos ha',mul_comm (Real.log a)]
    exact Real.exp_le_exp.mpr hscale
  refine le_trans ?_ (binaryReferenceSlope_lower hβ ha' hba)
  calc
    _ = 1/((2*(a : ℝ))^2*(a : ℝ)^q) := by rw [pow_add]; ring
    _ ≤ 1/((b : ℝ)^2*Real.exp (β*(b : ℝ))) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul (pow_le_pow_left₀ hb'.le hB _) hE (by positivity) (by positivity))
    _ ≤ _ := div_le_div_of_nonneg_right hg (by positivity)

theorem binaryLocalDisplacementWeight_inverse_nat_pow {a b q K : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 2*a)
    (hK : 0 < K) {m : Fin K → ℕ} {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    {β : ℝ} (hβ : 0 ≤ β) (hscale : β*(b : ℝ) ≤ (q : ℝ)*Real.log a)
    (hJ : 9*K ≤ 10*(∑ v, m v) → 0 < binaryCommonDisplacement hrows) :
    1/(4*(a : ℝ)^(q+2)) ≤ binaryLocalDisplacementWeight a b β hrows := by
  have hδ := binaryReferenceSlope_inverse_nat_pow ha hab hb hβ hscale
  have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hh : 0 < 1/(4*(a : ℝ)^(q+2)) := by positivity
  have hle : 1/(4*(a : ℝ)^(q+2)) ≤ 1 := (div_le_one (by positivity)).mpr
    (show (1 : ℝ) ≤ 4*(a : ℝ)^(q+2) from (by norm_num : (1 : ℝ) ≤ 4*1).trans
      (mul_le_mul_of_nonneg_left (one_le_pow₀ ha₁) (by norm_num)))
  unfold binaryLocalDisplacementWeight
  split_ifs with hs
  · exact le_min hle (hδ.trans (le_mul_of_one_le_right (hh.le.trans hδ)
      (binaryCommonDisplacement_one_le_of_pos hrows (hJ hs))))
  · have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
    exact le_min hle (hδ.trans (le_mul_of_one_le_right (hh.le.trans hδ) (one_le_pow₀ hK')))

/-- The outer arc of the actual paired integral is small on the
normalized, displacement-weighted scale of the inner Gaussian. -/
theorem binaryPairedContour_outer_relative {r : ℕ} (x : Configuration r) (hn : x.Normal)
    (hK : 0 < x.tail) (hba : x.b ≤ 2*x.a) {q i j : ℕ}
    {m : Fin x.tail → ℕ} (hm : m ∈ binarySmallCountSet x.tail i j)
    {rows : BinarySmallShapes x.tail} (hrows : rows ∈ binarySmallShapeSet m)
    (hJ : 9*x.tail ≤ 10*(∑ v, m v) → 0 < binaryCommonDisplacement hrows)
    {M β H c ε B : ℝ} (hM : 4 ≤ M) (hMa : M ≤ x.a) (hc : 0 < c) (hε : 0 < ε) (hB : 0 ≤ B)
    (hβ : 0 ≤ β) (hβM : β*M ≤ 4) (hβK : β*(x.tail : ℝ) ≤ 1)
    (hscale : β*(x.b : ℝ) ≤ (q : ℝ)*Real.log x.a)
    (hβlo : β = 0 ∨ c/(M*Real.sqrt M) ≤ β)
    (hH : 0 ≤ H) (hHπ : H ≤ Real.pi)
    (hsmall : 32*Real.pi*Real.exp 1*B ≤ ε*min (1/2) c*(x.a : ℝ))
    (hQ : ∀ θ, H ≤ |θ| → |θ| ≤ Real.pi → ‖binaryCommonHeadValue x.a x.b m rows β θ‖ ≤
      (B/(x.a : ℝ)^(q+9))*‖binaryCommonHeadValue x.a x.b m rows β 0‖)
    (hF : ∀ θ, H ≤ |θ| → |θ| ≤ Real.pi → ‖binaryCommonHeadValue x.b x.a m rows β θ‖ ≤
      (B/(x.a : ℝ)^(q+9))*‖binaryCommonHeadValue x.b x.a m rows β 0‖) :
    let u := binaryShiftedFrequency x.binaryU i j
    let U := binaryContourUnit x.binaryU β M
    let W := binaryLocalDisplacementWeight x.a x.b β hrows
    |(binaryPairedContourIntegral x.a x.b m rows u β).re*(2*Real.pi)-
        (∫ θ in -H..H, binaryPairedRealIntegrand x.a x.b m rows u β θ)| ≤
      ε*U*W*max ‖binaryCommonHeadValue x.a x.b m rows β 0‖ ‖binaryCommonHeadValue x.b x.a m rows β 0‖ := by
  intro u U W
  let Q := ‖binaryCommonHeadValue x.a x.b m rows β 0‖
  let F := ‖binaryCommonHeadValue x.b x.a m rows β 0‖
  let E := (4*Real.exp 1*B/(x.a : ℝ)^(q+9))*Real.exp (-(x.binaryU*β))*max Q F
  have ha := x.a_pos
  have hA : (1 : ℝ) ≤ x.a := by exact_mod_cast (show 1 ≤ x.a by have := x.a_ge_two; omega)
  have hW := binaryLocalDisplacementWeight_inverse_nat_pow (by have := x.a_ge_two; omega)
    hn.2.2.1 hba hK hrows hβ hscale hJ
  have hU := binaryContourUnit_polynomial_lower hA hM hMa x.binaryU_half_le hc hβlo
  have hU₀ : 0 < U := binaryContourUnit_pos (by have := x.binaryU_half_le; linarith) hβ (by linarith only [hM])
  have hβ₁ : β ≤ 1 := by nlinarith only [hβM,mul_le_mul_of_nonneg_left hM hβ]
  have hp : ((i+j : ℕ) : ℝ) ≤ x.tail := by
    have hcnt := (Finset.mem_filter.mp hm).2
    exact_mod_cast (show i+j ≤ x.tail by omega)
  have hpβ : ((i+j : ℕ) : ℝ)*β ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hp hβ
    nlinarith only [h,hβK]
  have hshift := x.binary_frequency_shift_le i j
  have he : Real.exp (β/2)*Real.exp (-(u*β)) ≤ Real.exp 1*Real.exp (-(x.binaryU*β)) := by
    rw [← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change |u-x.binaryU| ≤ ((i+j : ℕ) : ℝ)/2 at hshift
    nlinarith only [mul_le_mul_of_nonneg_right (abs_le.mp hshift).1 hβ,hpβ,hβ₁]
  have houter (θ : ℝ) (hθ : H ≤ |θ|) (hπ : |θ| ≤ Real.pi) :
      |binaryPairedRealIntegrand x.a x.b m rows u β θ| ≤ E := by
    have h := binaryPairedRealIntegrand_outer_bound (u := u) hβ (hQ θ hθ hπ) (hF θ hθ hπ)
    have hsum : Q+F ≤ 2*max Q F := by linarith only [le_max_left Q F,le_max_right Q F]
    calc
      _ ≤ _ := h
      _ = (2*B/(x.a : ℝ)^(q+9))*(Real.exp (β/2)*Real.exp (-(u*β)))*(Q+F) := by ring
      _ ≤ (2*B/(x.a : ℝ)^(q+9))*(Real.exp 1*Real.exp (-(x.binaryU*β)))*(2*max Q F) := by gcongr
      _ = E := by unfold E; ring
  have hbound := binaryPairedIntegral_outer_error m rows β u H E hH hHπ houter
  refine hbound.trans ?_
  have hE : 0 ≤ E := by unfold E Q F; positivity
  have hv₀ : 0 ≤ min (1/2) c := le_min (by norm_num) hc.le
  have hWE : 0 ≤ 1/(4*(x.a : ℝ)^(q+2)) := by positivity
  calc
    _ ≤ 2*Real.pi*E := mul_le_mul_of_nonneg_right (by linarith only [hH]) hE
    _ = (8*Real.pi*Real.exp 1*B/(x.a : ℝ)^(q+9))*Real.exp (-(x.binaryU*β))*max Q F := by unfold E; ring
    _ ≤ (ε*(min (1/2) c)/(4*(x.a : ℝ)^(q+8)))*Real.exp (-(x.binaryU*β))*max Q F := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (by unfold Q F; positivity)
      rw [show q+9 = (q+8)+1 by omega,pow_succ]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have hs := mul_le_mul_of_nonneg_right hsmall (pow_nonneg ha.le (q+8))
      nlinarith only [hs]
    _ = ε*((min (1/2) c)/(x.a : ℝ)^6*Real.exp (-(x.binaryU*β)))*(1/(4*(x.a : ℝ)^(q+2)))*max Q F := by
      rw [show q+8 = 6+(q+2) by omega,pow_add]
      field_simp [ha.ne']
    _ ≤ _ := by
      gcongr

end Foulkes.FixedScale
