import Foulkes.FixedScale.BinaryTailPositive

open scoped BigOperators

namespace Foulkes.FixedScale

noncomputable def Configuration.binaryRealTerm {r : ℕ} (x : Configuration r) (i j : ℕ)
    (m : Fin x.tail → ℕ) (rows : BinarySmallShapes x.tail) (β : ℝ) : ℝ :=
  (binaryPairedContourIntegral x.a x.b m rows
    (binaryShiftedFrequency (binarySchurFrequency x.rows) i j) β).re

/-- The real paired Fourier coefficient of each actual group is
independent of the chosen tilt. -/
theorem Configuration.binaryRealTerm_independent_of_tilt {r : ℕ} (x : Configuration r)
    (ha : 2*x.tail ≤ x.a) {i j : ℕ} {m : Fin x.tail → ℕ} (hm : m ∈ binarySmallCountSet x.tail i j)
    {rows : BinarySmallShapes x.tail} (hrows : rows ∈ binarySmallShapeSet m) (β γ : ℝ) :
    x.binaryRealTerm i j m rows β = x.binaryRealTerm i j m rows γ := by
  have hb := ha.trans x.a_le_b
  have hK : ∑ t : Fin (r+1), x.rows t.succ.succ = x.tail := rfl
  unfold Configuration.binaryRealTerm
  rw [binaryPairedContourIntegral_eq_sub,binaryPairedContourIntegral_eq_sub,
    binaryCommonGroupedContourIntegral_independent_of_tilt x.rows x.size hK ha (by omega) hm hrows β γ,
    binaryCommonGroupedContourIntegral_independent_of_tilt x.rows (x.size.trans (Nat.mul_comm _ _))
      hK hb (by omega) hm hrows β γ]

/-- The actual integer multiplicity gap expressed with real
paired Fourier coefficients. -/
theorem Configuration.multiplicity_difference_eq_binary_real_inversion {r : ℕ}
    (x : Configuration r) (ha : 2*x.tail ≤ x.a)
    (β : ℕ → ℕ → (Fin x.tail → ℕ) → BinarySmallShapes x.tail → ℝ) :
    (x.targetMultiplicity : ℝ)-(x.sourceMultiplicity : ℝ) =
      ∑ i ∈ Finset.range (r+2), ∑ j ∈ Finset.range (r+2),
        ∑ m ∈ binarySmallCountSet x.tail i j, ∑ rows ∈ binarySmallShapeSet m,
          (-1 : ℝ)^(i+j)*(binaryCommonTailCoefficientInt (fun h : Fin (r+1) ↦ x.rows h.succ.succ) i j rows : ℝ)*
            x.binaryRealTerm i j m rows (β i j m rows) := by
  have h := congrArg Complex.re (x.multiplicity_difference_eq_paired_grouped_inversion ha β)
  simp only [Complex.ofReal_re,Complex.re_sum] at h
  rw [h]
  refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦
    Finset.sum_congr rfl (fun m _ ↦ Finset.sum_congr rfl (fun rows _ ↦ ?_))))
  rw [binaryCommonTailCoefficient_eq_int]
  have hc : ((-1 : ℂ)^(i+j)*((binaryCommonTailCoefficientInt (fun h : Fin (r+1) ↦ x.rows h.succ.succ) i j rows : ℤ) : ℂ)) =
      (((-1 : ℝ)^(i+j)*(binaryCommonTailCoefficientInt (fun h : Fin (r+1) ↦ x.rows h.succ.succ) i j rows : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

end Foulkes.FixedScale
