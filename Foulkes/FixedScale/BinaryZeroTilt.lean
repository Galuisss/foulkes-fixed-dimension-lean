import Foulkes.FixedScale.BinaryPairedHookProduct
import Foulkes.FixedScale.BinaryComplexStrip
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Foulkes.Finite
open scoped BigOperators

namespace Foulkes.FixedScale

noncomputable def normalizedSin (x : ℝ) : ℝ := if x = 0 then 1 else Real.sin x/x

theorem normalizedSinh_mul_I (x : ℝ) :
    normalizedSinh ((x : ℂ)*Complex.I) = (normalizedSin x : ℂ) := by
  by_cases hx : x = 0
  · simp [hx,normalizedSin]
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  rw [normalizedSinh,ite_eq_right (mul_ne_zero hx' Complex.I_ne_zero),
    normalizedSin,ite_eq_right hx,Complex.sinh_mul_I,← Complex.ofReal_sin,Complex.ofReal_div]
  field_simp [Complex.I_ne_zero]

private theorem binaryVerticalPoint_zero_re (θ : ℝ) :
    binaryVerticalPoint 0 θ = (θ : ℂ)*Complex.I := by simp [binaryVerticalPoint]

private theorem normalizedSinh_pureImag_ne_zero {θ x M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M)
    (hθ : M*|θ| < 2) :
    normalizedSinh ((x : ℂ)*binaryVerticalPoint 0 θ/2) ≠ 0 := by
  have he : (x : ℂ)*binaryVerticalPoint 0 θ/2 = ((x*θ/2 : ℝ) : ℂ)*Complex.I := by
    rw [binaryVerticalPoint_zero_re]
    push_cast
    ring
  rw [he]
  apply Complex.slitPlane_ne_zero
  apply normalizedSinh_mem_slitPlane_half_strip
  · simp [Complex.mul_re]
  · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_one,zero_mul,add_zero,abs_div,abs_mul,abs_of_nonneg hx,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [mul_le_mul_of_nonneg_right hxM (abs_nonneg θ),hθ]

theorem binaryCommonHookLength_le_twice_tail {K i j : ℕ} {m : Fin K → ℕ}
    (hm : m ∈ binarySmallCountSet K i j) {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) (s : BinaryCommonCells rows) :
    binaryHookLength (rows s.1) s.2.1 s.2.2.val ≤ 2*K := by
  have hw := (Finset.mem_filter.mp hm).2
  have hl : ∑ v, m v ≤ K := (binaryWeightedCounts_ge_total m).trans (by omega)
  let v := s.1
  let j := s.2.1
  let c := s.2.2.val
  have hpart := (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows v)).1
  have hrow : rows v j ≤ m v := by
    rw [← hpart]
    exact Finset.single_le_sum (f := rows v) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hv : m v ≤ K := (Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ v)).trans hl
  change binaryHookLength (rows v) j c ≤ 2*K
  unfold binaryHookLength binaryHookLeg
  have hc := Finset.card_le_card
    (Finset.subset_univ ((Finset.Ioi j).filter (fun k ↦ c < rows v k)))
  simp only [Finset.card_univ,Fintype.card_fin] at hc
  omega

/-- An actual head factor is real at zero tilt on the inner arc. -/
theorem binaryCommonGroupedHeadFactor_zero_tilt_im_eq_zero {K d n i j : ℕ} (hd : 2*K ≤ d)
    {m : Fin K → ℕ} (hm : m ∈ binarySmallCountSet K i j)
    {rows : BinarySmallShapes K} (hrows : rows ∈ binarySmallShapeSet m)
    {θ : ℝ} (hθ : (((d+n+K : ℕ) : ℝ))*|θ| < 2) :
    (binaryGroupedHeadFactor (binaryHeadOnContour 0 θ)
      (binaryExtendCounts d n m) (binaryExtendShapes d rows)).im = 0 := by
  let z := binaryVerticalPoint 0 θ
  have hden (s : BinaryCommonCells rows) :
      binaryComplexQuantum z (binaryHookLength (rows s.1) s.2.1 s.2.2.val) ≠ 0 := by
    let h := binaryHookLength (rows s.1) s.2.1 s.2.2.val
    have hh := binaryCommonHookLength_le_twice_tail hm hrows s
    have hpos : 0 < h := binaryHookLength_pos s.2.2.isLt
    exact mul_ne_zero (by exact_mod_cast hpos.ne') (normalizedSinh_pureImag_ne_zero
      (by positivity : (0 : ℝ) ≤ h) (by exact_mod_cast (show h ≤ d+n+K by omega)) hθ)
  rw [binaryCommonGroupedHeadFactor_eq_complexHookProduct_closed hd hrows le_rfl hden]
  change (binaryCommonComplexHookProduct d n m rows z).im = _
  have hGauss (k : ℕ) (hk : k ∈ Finset.range (n-∑ v, m v)) :
      normalizedSinh ((((k : ℝ)+1 : ℝ) : ℂ)*z/2) ≠ 0 := by
    have hkn : k+1 ≤ n := (Finset.mem_range.mp hk).trans_le (Nat.sub_le _ _)
    exact normalizedSinh_pureImag_ne_zero (by positivity)
      (by exact_mod_cast (show k+1 ≤ d+n+K by omega)) hθ
  unfold binaryCommonComplexHookProduct
  rw [binaryComplexGaussianFactor_eq_normalizedSinhProduct_closed (by simp [z,binaryVerticalPoint,Complex.mul_re]) d _
      hGauss]
  unfold binaryNormalizedSinhProduct binaryComplexQuantum
  have hS (x : ℝ) :
      normalizedSinh ((x : ℂ)*z/2) = (normalizedSin (x*θ/2) : ℂ) := by
    have he : (x : ℂ)*z/2 = ((x*θ/2 : ℝ) : ℂ)*Complex.I := by
      dsimp [z]
      rw [binaryVerticalPoint_zero_re]
      push_cast
      ring
    rw [he,normalizedSinh_mul_I]
  push_cast only [← Complex.ofReal_natCast]
  simp_rw [hS]
  simp only [← Complex.ofReal_mul,← Complex.ofReal_div,← Complex.ofReal_prod,Complex.ofReal_im]

/-- The exact sine-sine amplitude on the zero-tilt inner arc. -/
theorem binaryZeroTilt_sine_amplitude {P : ℂ} (hP : P.im = 0) (u θ : ℝ) :
    (2*Complex.sinh (binaryVerticalPoint 0 θ/2)*P*
      Complex.exp (-(u : ℂ)*binaryVerticalPoint 0 θ)).re =
    2*Real.sin (θ/2)*Real.sin (u*θ)*P.re := by
  have hPre : P = (P.re : ℂ) := Complex.ext rfl (by simpa only [Complex.ofReal_im] using hP)
  rw [hPre,binaryVerticalPoint_zero_re]
  have he : (θ : ℂ)*Complex.I/2 = ((θ/2 : ℝ) : ℂ)*Complex.I := by push_cast; ring
  have hExp : -(u : ℂ)*((θ : ℂ)*Complex.I) = ((-(u*θ) : ℝ) : ℂ)*Complex.I := by push_cast; ring
  rw [he,Complex.sinh_mul_I,← Complex.ofReal_sin,hExp,Complex.exp_mul_I, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl]
  simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,mul_zero,mul_one,sub_zero,add_zero,zero_add,Real.sin_neg]
  ring

theorem binaryZeroTilt_sine_amplitude_bound (u θ : ℝ) :
    |2*Real.sin (θ/2)*Real.sin (u*θ)| ≤ |u| * θ^2 := by
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : 0 < (2 : ℝ))]
  have h₁ : |Real.sin (θ/2)| ≤ |θ/2| := Real.abs_sin_le_abs
  have h₂ : |Real.sin (u*θ)| ≤ |u*θ| := Real.abs_sin_le_abs
  rw [abs_div,abs_of_pos (by norm_num : 0 < (2 : ℝ))] at h₁
  rw [abs_mul] at h₂
  have h := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
  calc
    _ ≤ 2*(|θ|/2*(|u| * |θ|)) := by linarith
    _ = _ := by rw [← sq_abs θ]; ring

end Foulkes.FixedScale
