import Foulkes.FixedScale.BinaryLocalNormalized
import Foulkes.FixedScale.BinaryContourTail

open scoped BigOperators
open MeasureTheory

namespace Foulkes.FixedScale

theorem binaryPrincipalPoint_of_arcs {r : ℕ} (x : Configuration r) (hn : x.Normal)
    (hK : 0 < x.tail) (ha : 2*x.tail ≤ x.a)
    {m₀ : Fin x.tail → ℕ} (hm₀ : m₀ ∈ binarySmallCountSet x.tail 0 0)
    {rows₀ : BinarySmallShapes x.tail} (hrows₀ : rows₀ ∈ binarySmallShapeSet m₀)
    (hlong₀ : 9*x.tail ≤ 10*(∑ v, m₀ v)) (hJ₀ : 0 < binaryCommonDisplacement hrows₀)
    {M β H A c : ℝ} (hM : 0 < M) (hMc : M = Real.sqrt x.m) (hβ : 0 ≤ β) (hβM : β*M ≤ 4)
    (hβK : β*(x.tail : ℝ) ≤ 1) (hreg : ((x.a+x.b : ℕ) : ℝ) ≤ binaryCompactDiameter*M ∨ binaryWideTilt ≤ β*M)
    (hA : 0 ≤ A) (hc : 0 < c)
    (hLower : c*binaryContourUnit x.binaryU β M*binaryLocalDisplacementWeight x.a x.b β hrows₀*
        ‖binaryCommonHeadValue x.a x.b m₀ rows₀ β 0‖ ≤
      ∫ θ in -H..H, binaryPairedRealIntegrand x.a x.b m₀ rows₀ x.binaryU β θ)
    (hUpper : ∀ {i j : ℕ} {m : Fin x.tail → ℕ}, m ∈ binarySmallCountSet x.tail i j →
      ∀ {rows : BinarySmallShapes x.tail} (hrows : rows ∈ binarySmallShapeSet m),
      let u := binaryShiftedFrequency x.binaryU i j
      |∫ θ in -H..H, binaryPairedRealIntegrand x.a x.b m rows u β θ| ≤
        A*(1+(i+j : ℕ))*binaryContourUnit x.binaryU β M*binaryLocalDisplacementWeight x.a x.b β hrows*
        max ‖binaryCommonHeadValue x.a x.b m rows β 0‖ ‖binaryCommonHeadValue x.b x.a m rows β 0‖)
    (hOuter : ∀ {i j : ℕ} {m : Fin x.tail → ℕ}, m ∈ binarySmallCountSet x.tail i j →
      ∀ {rows : BinarySmallShapes x.tail} (hrows : rows ∈ binarySmallShapeSet m),
      (9*x.tail ≤ 10*(∑ v, m v) → 0 < binaryCommonDisplacement hrows) →
      let u := binaryShiftedFrequency x.binaryU i j
      |(binaryPairedContourIntegral x.a x.b m rows u β).re*(2*Real.pi)-
          (∫ θ in -H..H, binaryPairedRealIntegrand x.a x.b m rows u β θ)| ≤
        (c/2)*binaryContourUnit x.binaryU β M*binaryLocalDisplacementWeight x.a x.b β hrows*
          max ‖binaryCommonHeadValue x.a x.b m rows β 0‖ ‖binaryCommonHeadValue x.b x.a m rows β 0‖) :
    Nonempty (BinaryPrincipalPoint x hrows₀ ((A+c/2)/(2*Real.pi)) ((c/2)/(2*Real.pi)) 4
      binaryCompactDiameter binaryWideTilt) := by
  let U := binaryContourUnit x.binaryU β M
  have hU : 0 < U := binaryContourUnit_pos (by have h := x.binaryU_half_le; linarith only [h]) hβ hM
  have hπ : 0 < 2*Real.pi := by positivity
  have hq := (binaryCommonHeadValue_norm_swap_le hK ha hn.2.2.1 hm₀ hrows₀ hlong₀ hβ)
  have hδ : 0 ≤ binaryReferenceSlope β x.a x.b := by
    have hab : (x.a : ℝ) ≤ x.b := by exact_mod_cast x.a_le_b
    exact (div_nonneg (sub_nonneg.mpr hab) (by positivity)).trans (binaryReferenceSlope_lower hβ x.a_pos hab)
  have hu : binaryShiftedFrequency x.binaryU 0 0 = x.binaryU := by simp [binaryShiftedFrequency]
  refine ⟨⟨β,U,hβ,hU,by simpa only [← hMc] using hβM,hβK,by simpa only [← hMc] using hreg,?_,?_⟩⟩
  · have hO := hOuter hm₀ hrows₀ (fun _ ↦ hJ₀)
    dsimp only at hO
    rw [hu,max_eq_left hq] at hO
    have h := (abs_le.mp hO).1
    rw [x.binaryRealTerm_independent_of_tilt ha hm₀ hrows₀ 0 β]
    unfold Configuration.binaryRealTerm
    change (c/2)/(2*Real.pi)*U*binaryLocalDisplacementWeight x.a x.b β hrows₀*
      ‖binaryCommonHeadValue x.a x.b m₀ rows₀ β 0‖ ≤
      (binaryPairedContourIntegral x.a x.b m₀ rows₀ (binaryShiftedFrequency x.binaryU 0 0) β).re
    rw [hu]
    apply (le_of_mul_le_mul_right ?_ hπ)
    calc
      _ = (c/2)*U*binaryLocalDisplacementWeight x.a x.b β hrows₀*
        ‖binaryCommonHeadValue x.a x.b m₀ rows₀ β 0‖ := by field_simp [Real.pi_ne_zero]
      _ ≤ _ := by linarith only [h,hLower]
  · intro i j m hm rows hrows
    let u := binaryShiftedFrequency x.binaryU i j
    let W := binaryLocalDisplacementWeight x.a x.b β hrows
    let Q := max ‖binaryCommonHeadValue x.a x.b m rows β 0‖ ‖binaryCommonHeadValue x.b x.a m rows β 0‖
    have hQ : 0 ≤ Q := (norm_nonneg _).trans (le_max_left _ _)
    have hW : 0 ≤ W := by
      unfold W binaryLocalDisplacementWeight
      split_ifs with hlong
      · exact le_min (by norm_num) (mul_nonneg hδ (binaryCommonDisplacement_nonneg hK hm hrows hlong))
      · exact le_min (by norm_num) (by positivity)
    have hJ' : (9*x.tail ≤ 10*(∑ v, m v) → 0 < binaryCommonDisplacement hrows) ∨
        ∃ hlong : 9*x.tail ≤ 10*(∑ v, m v), binaryCommonDisplacement hrows = 0 := by
      by_cases hlong : 9*x.tail ≤ 10*(∑ v, m v)
      · rcases (binaryCommonDisplacement_nonneg hK hm hrows hlong).eq_or_lt with hJ | hJ
        · exact Or.inr ⟨hlong,hJ.symm⟩
        · exact Or.inl (fun _ ↦ hJ)
      · exact Or.inl (fun h ↦ (hlong h).elim)
    rw [x.binaryRealTerm_independent_of_tilt ha hm hrows 0 β]
    change |(binaryPairedContourIntegral x.a x.b m rows u β).re| ≤
      (A+c/2)/(2*Real.pi)*(1+(i+j : ℕ))*U*W*Q
    rcases hJ' with hJ | ⟨hlong,hJ⟩
    · let I := ∫ θ in -H..H, binaryPairedRealIntegrand x.a x.b m rows u β θ
      let J := (binaryPairedContourIntegral x.a x.b m rows u β).re
      have hIn : |I| ≤ A*(1+(i+j : ℕ))*U*W*Q := hUpper hm hrows
      have hOut : |J*(2*Real.pi)-I| ≤ (c/2)*U*W*Q := hOuter hm hrows hJ
      have h1 : (1 : ℝ) ≤ 1+(i+j : ℕ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c/2 by positivity)
      have h3 : (c/2)*U*W*Q ≤ (c/2)*(1+(i+j : ℕ))*U*W*Q := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hU.le) hW) hQ
        simpa only [mul_one] using h
      apply (le_of_mul_le_mul_right ?_ hπ)
      calc
        _ = |J*(2*Real.pi)| := by rw [abs_mul,abs_of_pos hπ]
        _ ≤ |J*(2*Real.pi)-I|+|I| := by
          simpa only [sub_add_cancel] using abs_add_le (J*(2*Real.pi)-I) I
        _ ≤ (c/2)*U*W*Q + A*(1+(i+j : ℕ))*U*W*Q := add_le_add hOut hIn
        _ ≤ (c/2)*(1+(i+j : ℕ))*U*W*Q + A*(1+(i+j : ℕ))*U*W*Q := add_le_add_left h3 _
        _ = _ := by field_simp [Real.pi_ne_zero]; ring
    · rw [binaryPairedContourIntegral_eq_zero_of_displacement_eq_zero hK ha x.a_le_b hm hrows hlong hJ hβ,
        Complex.zero_re,abs_zero]
      positivity

end Foulkes.FixedScale
