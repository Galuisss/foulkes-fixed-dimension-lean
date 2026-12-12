import Foulkes.MarkedBinary.HigherMarkers
import Foulkes.FrameCommonRowsFactors
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open Foulkes.FrameInterpolation
open scoped BigOperators Classical
noncomputable section

private theorem binaryLinear_eq_coord (v : Fin 2 → ℂ) : binaryLinear v = coordinateLinear v := rfl

theorem binary_dehomogenize_degree {K : Type*} [Field K] {b : ℕ}
    (A : MvPolynomial (Fin 2) K) (hom : A.IsHomogeneous b) :
    (aeval ![(Polynomial.X : Polynomial K), 1] A).natDegree ≤ b := by
  let e : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K := aeval ![Polynomial.X, 1]
  change (e A).natDegree ≤ b
  rw [← A.support_sum_monomial_coeff, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  have hs := hom (mem_support_iff.mp hd)
  change d.weight (fun _ => (1:ℕ)) = b at hs
  simp only [Finsupp.weight_eq_sum, smul_eq_mul, mul_one, Fin.sum_univ_two] at hs
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [e,map_mul,aeval_C,map_pow,aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,one_pow,mul_one]
  change (Polynomial.C (A.coeff d) * Polynomial.X ^ d 0).natDegree ≤ b
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

private theorem binary_factors {b : ℕ} (A : Binary) (h0 : A ≠ 0) (hhom : A.IsHomogeneous b) :
    SplitFactors b A := by
  let P : Polynomial ℂ := aeval ![Polynomial.X,1] A
  have hA : P.homogenize b = A := Polynomial.homogenize_eq_of_isHomogeneous hhom rfl
  have hd : P.natDegree ≤ b := binary_dehomogenize_degree A hhom
  have hP : P ≠ 0 := by
    intro hp
    rw [hp,Polynomial.homogenize_zero] at hA
    exact h0 hA.symm
  let L (r : ℂ) : Fin 2 → ℂ := ![1,-r]
  have hL (r : ℂ) : coordinateLinear (L r) = X 0 - C r * X 1 := by
    simp [coordinateLinear, L, Fin.sum_univ_two, sub_eq_add_neg]
  have hroots : SplitFactors P.natDegree
      ((P.roots.map (fun r => X 0 - C r * X 1 : ℂ → Binary)).prod) := by
    refine ⟨1,one_ne_zero,P.roots.toList.map L,by simp [← (IsAlgClosed.splits P).natDegree_eq_card_roots],?_⟩
    simp only [map_one,one_mul,List.map_map,Function.comp_def,hL]
    rw [← Multiset.prod_coe,← Multiset.map_coe,Multiset.coe_toList]
  rw [← hA, homogenize_eq_product_linearFactors P hd, ← mul_assoc]
  have h := (hroots.smul _ (Polynomial.leadingCoeff_ne_zero.mpr hP)).mul
    (splitFactors_X_pow (1:Fin 2) (b-P.natDegree))
  rwa [Nat.add_sub_of_le hd] at h

/-- Every binary form of positive degree is a product of that many binary
linear forms over the complex numbers. -/
theorem exists_binary_split {b : ℕ} (hb : 0 < b) (A : Binary) (hom : A.IsHomogeneous b) :
    ∃ v : Fin b → Fin 2 → ℂ, A = ∏ i, binaryLinear (v i) := by
  by_cases hA : A=0
  · refine ⟨fun _ _ => 0,?_⟩
    rw [hA]
    symm
    exact Finset.prod_eq_zero (mem_univ (⟨0,hb⟩ : Fin b)) (by simp [binaryLinear])
  obtain ⟨s,_,v,hv⟩ := splitFactors_to_fin (binary_factors A hA hom)
  let i : Fin b := ⟨0,hb⟩
  refine ⟨Function.update v i (s • v i),?_⟩
  rw [hv, ← Finset.mul_prod_erase univ _ (mem_univ i), ← mul_assoc]
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), Function.update_self]
  apply congrArg₂ (fun (P Q : Binary) => P*Q)
  · simp [binaryLinear_eq_coord,coordinateLinear,Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, mul_add]
  · apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1, binaryLinear_eq_coord]

end
end Foulkes.MarkedBinary
