import Foulkes.FixedScale.BinaryPrincipalTail
import Foulkes.Plethysm.Positive
import Foulkes.Parts.SchurProduct
import Foulkes.Parts.ElementaryPositive

open Foulkes.Finite MvPolynomial
open scoped BigOperators

namespace Foulkes.FixedScale

noncomputable def binaryCommonTailCoefficientInt {r K : ℕ} (tail : Fin r → ℕ)
    (i j : ℕ) (rows : BinarySmallShapes K) : ℤ :=
  (stripAlternant (weightStaircase r)*esymm (Fin r) ℤ i*esymm (Fin r) ℤ j*
    ∏ v : Fin K, rectangularCauchyCoefficient (innerWeight r (v.val+1))
      (binaryShiftedPartition (rows v))).coeff (stripExponent (binaryShiftedPartition tail))

theorem map_rectangularCauchy_innerWeight {r s v : ℕ} (l : Fin s → ℕ) :
    MvPolynomial.map (Int.castRingHom ℂ) (rectangularCauchyCoefficient (innerWeight r v) l) =
      binaryTailCauchyCoefficient (r := r) (v := v) l := by
  rw [rectangularCauchyCoefficient_map]
  change rectangularCauchyCoefficient _ l = rectangularCauchyCoefficient (binaryTailAlphabet r v) l
  congr 1
  funext a
  rw [← Plethysm.monomial_alphabet]
  simp [binaryTailAlphabet]

theorem binaryCommonTailCoefficient_eq_int {r K : ℕ} (tail : Fin r → ℕ)
    (i j : ℕ) (rows : BinarySmallShapes K) :
    binaryCommonTailCoefficient tail i j rows =
      (binaryCommonTailCoefficientInt tail i j rows : ℂ) := by
  have hmap (k : ℕ) : MvPolynomial.map (Int.castRingHom ℂ) (esymm (Fin r) ℤ k) =
      esymm (Fin r) ℂ k := by simp [esymm]
  unfold binaryCommonTailCoefficient binaryCommonTailFactor binaryCommonTailCoefficientInt
  change _ = (Int.castRingHom ℂ) _
  rw [← MvPolynomial.coeff_map]
  simp only [map_mul,map_prod,hmap,map_rectangularCauchy_innerWeight,binaryTailAlternant]
  rfl

theorem binaryCommonTailCoefficientInt_nonneg {r K : ℕ} {tail : Fin r → ℕ}
    (htail : Antitone tail) (i j : ℕ) {m : Fin K → ℕ} {rows : BinarySmallShapes K}
    (hrows : rows ∈ binarySmallShapeSet m) :
    0 ≤ binaryCommonTailCoefficientInt tail i j rows := by
  classical
  let F (v : Fin K) := rectangularCauchyCoefficient (innerWeight r (v.val+1))
    (binaryShiftedPartition (rows v))
  have hFp (v : Fin K) : Parts.SchurPositive (F v) :=
    Plethysm.schur_positive (binaryPartitionSet_mem_iff.mp (Fintype.mem_piFinset.mp hrows v)).2
  have hFs (v : Fin K) : (F v).IsSymmetric := Plethysm.symmetric _
  have hprod (S : Finset (Fin K)) : Parts.SchurPositive (∏ v ∈ S, F v) ∧
      (∏ v ∈ S, F v).IsSymmetric := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact ⟨by simpa only [esymm_zero] using Parts.schurPositive_esymm r 0,
        fun σ ↦ map_one _⟩
    | insert v S hv ih =>
      rw [Finset.prod_insert hv]
      refine ⟨(hFp v).mul ih.1 (hFs v) ih.2,?_⟩
      intro σ
      rw [map_mul,hFs v σ,ih.2 σ]
  have hE₁ := Parts.schurPositive_esymm r i
  have hE₂ := Parts.schurPositive_esymm r j
  have hs₁ := esymm_isSymmetric (Fin r) ℤ i
  have hs₂ := esymm_isSymmetric (Fin r) ℤ j
  have hs : (esymm (Fin r) ℤ i*esymm (Fin r) ℤ j).IsSymmetric := by
    intro σ
    rw [map_mul,hs₁ σ,hs₂ σ]
  have hp := (hE₁.mul hE₂ hs₁ hs₂).mul (hprod Finset.univ).1 hs (hprod Finset.univ).2 tail htail
  unfold binaryCommonTailCoefficientInt
  have he : stripAlternant (weightStaircase r)*esymm (Fin r) ℤ i*esymm (Fin r) ℤ j*
      (∏ v, F v) = esymm (Fin r) ℤ i*esymm (Fin r) ℤ j*(∏ v, F v)*
      stripAlternant (weightStaircase r) := by ring
  change 0 ≤ (_*(∏ v,F v)).coeff _
  rw [he]
  exact hp

end Foulkes.FixedScale
