import Foulkes.FixedScale.BinaryColorTableauWeight
import Foulkes.FixedScale.BinaryShortProducts
import Foulkes.FixedScale.BinaryOrdinarySchurOrder

open scoped BigOperators Classical
open Foulkes.Finite MvPolynomial

namespace Foulkes.FixedScale

open Parts Plethysm

private theorem schurPositive_one (r : ℕ) : SchurPositive (1 : MvPolynomial (Fin r) ℤ) := by
  simpa only [esymm_zero] using schurPositive_esymm r 0

private theorem schurPositive_C_smul {r : ℕ} {a : ℤ} {P : MvPolynomial (Fin r) ℤ}
    (ha : 0 ≤ a) (hP : SchurPositive P) : SchurPositive (C a*P) := by
  intro shape hshape
  rw [mul_assoc,coeff_C_mul]
  exact mul_nonneg ha (hP shape hshape)

private theorem schurPositive_mul_difference {r : ℕ} {p q P Q : MvPolynomial (Fin r) ℤ}
    (hp : SchurPositive p) (hQ : SchurPositive Q) (hL : SchurPositive (P-p)) (hR : SchurPositive (Q-q))
    (hps : p.IsSymmetric) (hqs : q.IsSymmetric) (hPs : P.IsSymmetric) (hQs : Q.IsSymmetric) :
    SchurPositive (P*Q-p*q) := by
  rw [show P*Q-p*q=(P-p)*Q+p*(Q-q) by ring]
  have hLs : (P-p).IsSymmetric := fun σ ↦ by rw [map_sub,hPs σ,hps σ]
  have hRs : (Q-q).IsSymmetric := fun σ ↦ by rw [map_sub,hQs σ,hqs σ]
  exact (hL.mul hQ hLs hQs).add (hp.mul hR hps hRs)

private theorem schurPositive_pow_difference {r : ℕ} {p q : MvPolynomial (Fin r) ℤ}
    (hp : SchurPositive p) (hq : SchurPositive q) (h : SchurPositive (q-p))
    (hps : p.IsSymmetric) (hqs : q.IsSymmetric) (n : ℕ) : SchurPositive (q^n-p^n) := by
  have hPow {f : MvPolynomial (Fin r) ℤ} (hf : SchurPositive f) (hfs : f.IsSymmetric) (k : ℕ) :
      SchurPositive (f^k) := by
    induction k with
    | zero => simpa only [pow_zero] using schurPositive_one r
    | succ k ih =>
      rw [pow_succ]
      exact ih.mul hf (fun σ ↦ by rw [map_pow,hfs σ]) hfs
  induction n with
  | zero => simpa only [pow_zero,sub_self] using (SchurPositive.zero (t := r))
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact schurPositive_mul_difference (hPow hp hps n) hq ih h
      (fun σ ↦ by rw [map_pow,hps σ]) hps (fun σ ↦ by rw [map_pow,hqs σ]) hqs

private theorem binarySingleColorTableauSum_nonneg_symmetric (r v K n : ℕ) :
    SchurPositive (binarySingleColorTableauSum r v K n) ∧ (binarySingleColorTableauSum r v K n).IsSymmetric := by
  unfold binarySingleColorTableauSum
  constructor
  · apply SchurPositive.sum
    intro ρ _
    exact schurPositive_C_smul (Int.natCast_nonneg _) (Plethysm.schur_positive
      (binaryPartitionSet_mem_iff.mp ρ.property).2)
  · intro σ
    simp only [map_sum,map_mul,rename_C,Plethysm.symmetric _ σ]

private theorem binaryProductTableauWeights_expand {r K : ℕ} (tail : Fin r → ℕ) (i j : ℕ)
    (m : Fin K → ℕ) :
    ((esymm (Fin r) ℤ i*esymm (Fin r) ℤ j*(∏ v : Fin K, binarySingleColorTableauSum r (v.val+1) K (m v))*
        stripAlternant (weightStaircase r)).coeff (stripExponent (binaryShiftedPartition tail))) =
      ∑ rows : ↥(binarySmallShapeSet m),
        (binaryCommonTableauWeight rows.property : ℤ)*binaryCommonTailCoefficientInt tail i j rows.val := by
  let P (v : Fin K) := binaryPartitionSet K (m v)
  let f (v : Fin K) (ρ : Fin K → ℕ) : MvPolynomial (Fin r) ℤ :=
    if hρ : ρ ∈ P v then C (binaryStandardCount ⟨ρ,(binaryPartitionSet_mem_iff.mp hρ).2⟩ : ℤ)*
      rectangularCauchyCoefficient (innerWeight r (v.val+1)) (binaryShiftedPartition ρ) else 0
  have hf (v : Fin K) : binarySingleColorTableauSum r (v.val+1) K (m v) = ∑ ρ ∈ P v, f v ρ := by
    unfold binarySingleColorTableauSum
    rw [← Finset.sum_coe_sort (P v) (f v)]
    exact Finset.sum_congr rfl (fun ρ _ ↦ by rw [show f v ρ.val = _ from dite_eq_left ρ.property])
  simp_rw [hf]
  rw [Finset.prod_univ_sum]
  change (((esymm (Fin r) ℤ i*esymm (Fin r) ℤ j)*
    (∑ rows ∈ binarySmallShapeSet m, ∏ v, f v (rows v)))*stripAlternant (weightStaircase r)).coeff _ = _
  rw [← Finset.sum_coe_sort (binarySmallShapeSet m),Finset.mul_sum,Finset.sum_mul,coeff_sum]
  refine Finset.sum_congr rfl (fun rows _ ↦ ?_)
  have hP (v : Fin K) : rows.val v ∈ P v := Fintype.mem_piFinset.mp rows.property v
  have hF (v : Fin K) : f v (rows.val v) = C (binaryStandardCount
      ⟨rows.val v,(binaryPartitionSet_mem_iff.mp (hP v)).2⟩ : ℤ)*rectangularCauchyCoefficient
        (innerWeight r (v.val+1)) (binaryShiftedPartition (rows.val v)) := dite_eq_left (hP v)
  simp_rw [hF]
  rw [Finset.prod_mul_distrib,← map_prod]
  unfold binaryCommonTableauWeight binaryCommonTailCoefficientInt
  rw [Nat.cast_prod,← coeff_C_mul]
  congr 1
  ring

/-- The actual grouped tail coefficients, weighted by the product of
standard-tableau counts of their color shapes, sum to at most the
standard-tableau count of the final tail shape. -/
theorem binaryCommonTailCoefficientInt_weighted_sum_le {r K i j : ℕ} {tail : Fin (r+1) → ℕ}
    (htail : Antitone tail) (hsize : (∑ v, tail v) = K) {m : Fin K → ℕ}
    (hm : m ∈ binarySmallCountSet K i j) :
    (∑ rows : ↥(binarySmallShapeSet m), (binaryCommonTableauWeight rows.property : ℤ)*
      binaryCommonTailCoefficientInt tail i j rows.val) ≤ (binaryStandardCount ⟨tail,htail⟩ : ℤ) := by
  let X₁ : MvPolynomial (Fin (r+1)) ℤ := ∑ v, X v
  let E (n : ℕ) := esymm (Fin (r+1)) ℤ n
  let P (v : Fin K) := binarySingleColorTableauSum (r+1) (v.val+1) K (m v)
  let Q (v : Fin K) := X₁^((v.val+1)*m v)
  have hXs : X₁.IsSymmetric := by
    unfold X₁
    rw [← esymm_one]
    exact esymm_isSymmetric _ _ _
  have hPow (n : ℕ) : SchurPositive (X₁^n) := binarySum_X_pow_schurPositive (r+1) n
  have hPosP (v : Fin K) := binarySingleColorTableauSum_nonneg_symmetric (r+1) (v.val+1) K (m v)
  have hQs (v : Fin K) : (Q v).IsSymmetric := fun σ ↦ by unfold Q; rw [map_pow,hXs σ]
  have hColor (v : Fin K) : SchurPositive (Q v-P v) := by
    let hv := completeWeight (innerWeight (r+1) (v.val+1)) 1
    have hEqP : hv = plethysmWeight (r+1) (v.val+1) 1 := rfl
    have heq : hv = hAdams (r+1) 1 (v.val+1) := hEqP.trans (plethysmWeight_one_outer _ _)
    have hs : hv.IsSymmetric := by rw [hEqP]; apply plethysmWeight_isSymmetric
    have hp : SchurPositive hv := by
      rw [hEqP]
      exact (IsOrbitPolynomial.plethysm (r+1) (v.val+1) 1).schurPositive
    have hBase : SchurPositive (X₁^(v.val+1)-hv) := by
      rw [heq]
      exact binaryComplete_schur_le_sum_X_pow r _
    have hPower := schurPositive_pow_difference hp (hPow (v.val+1)) hBase hs
      (fun σ ↦ by rw [map_pow,hXs σ]) (m v)
    have hSum := binarySingleColorTableauSum_schur_le (r+1) (v.val+1) K (m v)
    rw [show Q v-P v = ((X₁^(v.val+1))^(m v)-hv^(m v))+(hv^(m v)-P v) by unfold Q; rw [pow_mul]; ring]
    exact hPower.add hSum
  have hPr (T : Finset (Fin K)) : SchurPositive (∏ v ∈ T, P v) ∧
      (∏ v ∈ T, P v).IsSymmetric ∧ (∏ v ∈ T, Q v).IsSymmetric ∧
      SchurPositive ((∏ v ∈ T, Q v)-(∏ v ∈ T, P v)) := by
    induction T using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty,sub_self] using
        (show SchurPositive (1 : MvPolynomial (Fin (r+1)) ℤ) ∧
          (1 : MvPolynomial (Fin (r+1)) ℤ).IsSymmetric ∧ (1 : MvPolynomial (Fin (r+1)) ℤ).IsSymmetric ∧
          SchurPositive (0 : MvPolynomial (Fin (r+1)) ℤ) from
          ⟨schurPositive_one _,fun _ ↦ map_one _,fun _ ↦ map_one _,SchurPositive.zero⟩)
    | insert v T hv ih =>
      simp only [Finset.prod_insert hv]
      obtain ⟨hPP,hPs,hQs',hOrd⟩ := ih
      have hQ : SchurPositive (∏ i ∈ T, Q i) := by
        unfold Q
        rw [Finset.prod_pow_eq_pow_sum]
        exact hPow _
      exact ⟨(hPosP v).1.mul hPP (hPosP v).2 hPs,
        (hPosP v).2.mul hPs, (hQs v).mul hQs',
        schurPositive_mul_difference (hPosP v).1 hQ (hColor v) hOrd (hPosP v).2 hPs (hQs v) hQs'⟩
  have hE (k : ℕ) := binaryElementary_schur_le_sum_X_pow (r+1) k
  have hEs (k : ℕ) : (E k).IsSymmetric := esymm_isSymmetric _ _ _
  have hXps (k : ℕ) : (X₁^k).IsSymmetric := fun σ ↦ by rw [map_pow,hXs σ]
  have hCross := schurPositive_mul_difference (schurPositive_esymm (r+1) i) (hPow j)
    (hE i) (hE j) (hEs i) (hEs j) (hXps i) (hXps j)
  have hQprod : SchurPositive (∏ v : Fin K, Q v) := by
    unfold Q
    rw [Finset.prod_pow_eq_pow_sum]
    exact hPow _
  have h := schurPositive_mul_difference ((schurPositive_esymm (r+1) i).mul
    (schurPositive_esymm (r+1) j) (hEs i) (hEs j)) hQprod hCross (hPr Finset.univ).2.2.2
      ((hEs i).mul (hEs j)) (hPr Finset.univ).2.1 ((hXps i).mul (hXps j)) (hPr Finset.univ).2.2.1
  have hK := (Finset.mem_filter.mp hm).2
  have hQ : X₁^i*X₁^j*(∏ v : Fin K, Q v) = X₁^K := by
    unfold Q
    rw [Finset.prod_pow_eq_pow_sum,← pow_add,← pow_add]
    congr 1
    unfold binaryWeightedCounts at hK
    omega
  rw [hQ] at h
  have hcoef := h tail htail
  rw [sub_mul,coeff_sub,binaryWeylCoeff_sum_X_pow tail htail hsize] at hcoef
  have hOrd := sub_nonneg.mp hcoef
  exact (le_of_eq (binaryProductTableauWeights_expand tail i j m).symm).trans hOrd

end Foulkes.FixedScale
