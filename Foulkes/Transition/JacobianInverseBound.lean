import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Foulkes.FixedScale.Transition

open Finset Matrix
open scoped BigOperators Classical Matrix
noncomputable section

/-- A symmetric real Hessian with a uniform quadratic lower bound
has a corresponding quantitative determinant bound. -/
theorem det_ge_of_quadratic_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hQ : ∀ w : ι → ℝ, c*(∑ i, (w i)^2) ≤ w ⬝ᵥ (A *ᵥ w)) :
    c^(Fintype.card ι) ≤ A.det := by
  have he (i : ι) : c ≤ hA.eigenvalues i := by
    let w : ι → ℝ := hA.eigenvectorBasis i
    have hn : ∃ j, w j ≠ 0 := by
      by_contra! hh
      have hz : hA.eigenvectorBasis i = 0 := by
        ext j
        exact hh j
      exact (hA.eigenvectorBasis.toBasis.ne_zero i) hz
    obtain ⟨j,hj⟩ := hn
    have hp : 0 < ∑ k, (w k)^2 := (sq_pos_of_ne_zero hj).trans_le
      (single_le_sum (s:=univ) (f:=fun k => (w k)^2) (fun _ _ => sq_nonneg _) (mem_univ j))
    have hh := hQ w
    rw [show A *ᵥ w = hA.eigenvalues i • w from hA.mulVec_eigenvectorBasis i] at hh
    rw [dotProduct_smul,smul_eq_mul,dotProduct] at hh
    simp only [pow_two] at hh hp
    exact (mul_le_mul_iff_of_pos_right hp).mp hh
  rw [hA.det_eq_prod_eigenvalues]
  simpa only [RCLike.ofReal_real_eq_id,id_eq,prod_const,card_univ] using (prod_le_prod₀ (s:=univ) (fun _ _ => hc) (fun i _ => he i))

/-- A coefficientwise matrix bound gives a determinant bound
independent of any conditioning of its diagonal similarity. -/
theorem abs_det_le_of_entry_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    {M : ℝ} (_hM : 0 ≤ M) (h : ∀ i j, |A i j| ≤ M) :
    |A.det| ≤ (Fintype.card ι).factorial * M^(Fintype.card ι) := by
  rw [Matrix.det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, M^(Fintype.card ι) := by
      apply sum_le_sum
      intro σ _
      have hσ : |(σ.sign:ℝ)| = 1 := by
        rcases Int.units_eq_one_or σ.sign with he|he <;> simp [he]
      simp only [abs_mul,hσ,one_mul,abs_prod]
      simpa only [prod_const,card_univ] using
        prod_le_prod₀ (s:=univ) (fun _ _ => abs_nonneg _) (fun i _ => h (σ i) i)
    _ = _ := by simp [Fintype.card_perm]

/-- The nonsymmetric normalization of a positive definite spatial
Jacobian has a uniformly bounded inverse when its row-normalized
entries are bounded. The bound uses no ratio of diagonal scales. -/
theorem rowNormalizedJacobian_inverse_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hA : A.IsHermitian) {c M : ℝ} (hc : 0 < c) (hM : 1 ≤ M)
    (hQ : ∀ w : ι → ℝ, c*(∑ i, (w i)^2) ≤ w ⬝ᵥ (A *ᵥ w))
    (hJ : ∀ i j, |(diagonal (fun i => (d i)⁻¹)*A*diagonal d) i j| ≤ M) :
    let J := diagonal (fun i => (d i)⁻¹)*A*diagonal d
    0 < J.det ∧ ∀ i j, |J⁻¹ i j| ≤ (Fintype.card ι).factorial*M^(Fintype.card ι)/c^(Fintype.card ι) := by
  let J := diagonal (fun i => (d i)⁻¹)*A*diagonal d
  have hdJ : J.det = A.det := by
    unfold J
    rw [det_mul,det_mul,det_diagonal,det_diagonal,mul_right_comm,← prod_mul_distrib]
    simp only [inv_mul_cancel₀ (hd _).ne',prod_const_one,one_mul]
  have hdet' : c^(Fintype.card ι) ≤ J.det := by
    rw [hdJ]
    exact det_ge_of_quadratic_lower A hA hc.le hQ
  have hpos : 0 < J.det := (pow_pos hc _).trans_le hdet'
  refine ⟨hpos,fun i j => ?_⟩
  have hupdate (k l : ι) : |(J.updateRow j (Pi.single i 1)) k l| ≤ M := by
    by_cases hkj : k=j
    · subst k
      rw [updateRow_self]
      by_cases hli : l=i
      · simpa [hli] using hM
      · simpa [Pi.single_eq_of_ne hli] using (zero_le_one.trans hM)
    · rw [updateRow_ne hkj]
      exact hJ k l
  have hAdj := abs_det_le_of_entry_bound (J.updateRow j (Pi.single i 1)) (zero_le_one.trans hM) hupdate
  rw [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,abs_mul,Matrix.adjugate_apply,
    Ring.inverse_eq_inv,abs_inv,abs_of_pos hpos,← div_eq_inv_mul]
  exact div_le_div₀ (by positivity) hAdj (pow_pos hc _) hdet'

/-- A uniform inverse-entry bound gives the reference residual lower
bound in the coordinate supremum norm. -/
theorem norm_le_mul_norm_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Matrix ι ι ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hdet : 0 < J.det) (hInv : ∀ i j, |J⁻¹ i j| ≤ M)
    (v : ι → ℝ) : ‖v‖ ≤ (Fintype.card ι:ℝ)*M*‖J *ᵥ v‖ := by
  have he : J⁻¹ *ᵥ (J *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hdet.ne'.isUnit,Matrix.one_mulVec]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [← congrFun he i,Real.norm_eq_abs,Matrix.mulVec,dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hk (j : ι) : |(J⁻¹ i j)*(J *ᵥ v) j| ≤ M*‖J *ᵥ v‖ := by
    rw [abs_mul,← Real.norm_eq_abs ((J *ᵥ v) j)]
    exact mul_le_mul (hInv i j) (norm_le_pi_norm _ j) (norm_nonneg _) hM
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_assoc] using sum_le_sum (s:=univ) (fun j _ => hk j)

end
end Foulkes.FixedScale.Transition
