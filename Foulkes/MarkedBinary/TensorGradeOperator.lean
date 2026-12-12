import Foulkes.MarkedBinary.TensorAlternatingBound

namespace Foulkes.MarkedBinary

open Module TensorProduct
open scoped BigOperators Classical TensorProduct
noncomputable section

variable {K M N ι : Type} [Field K] [CharZero K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

omit [CharZero K] in
private theorem tensorEvenSum_oddSum_shift (p G f : Module.End K M) (H g : Module.End K N)
    (c : K) (hG : Commute G p) (hf : G*f-f*G = c • f) (hg : H*g-g*H = c • g) :
    let E : Module.End K (M ⊗[K] N) :=
      TensorProduct.map G LinearMap.id + TensorProduct.map LinearMap.id H
    let D := tensorOddSum p f g
    E*D-D*E = c • D := by
  dsimp only
  apply TensorProduct.ext'
  intro x y
  have hx : G (f x) - f (G x) = c • f x := DFunLike.congr_fun hf x
  have hy : H (g y) - g (H y) = c • g y := DFunLike.congr_fun hg y
  have hp : G (p x) = p (G x) := DFunLike.congr_fun hG.eq x
  have hc₁ := congrArg (fun t : M => t ⊗ₜ[K] y) hx
  have hc₂ := congrArg (fun t : N => p x ⊗ₜ[K] t) hy
  simp only [TensorProduct.sub_tmul,← TensorProduct.smul_tmul'] at hc₁
  simp only [TensorProduct.tmul_sub,TensorProduct.tmul_smul] at hc₂
  simp only [LinearMap.sub_apply,Module.End.mul_apply,LinearMap.add_apply,
    tensorOddSum_tmul,map_add,TensorProduct.map_tmul,LinearMap.id_apply,
    LinearMap.smul_apply,hp,smul_add]
  rw [← hc₁,← hc₂]
  abel

omit [CharZero K] in
/-- An odd operator raising one-factor degree by c raises the tensor degree
by the same amount. -/
theorem tensorPowerOddSum_degree_shift (p E f : Module.End K M) (c : K)
    (hE : Commute E p) (hf : E*f-f*E = c • f) (n : ℕ) :
    let D := tensorPowerOddSum p f n
    let G := tensorPowerEvenSum E n
    G*D-D*G = c • D := by
  induction n with
  | zero => simp [tensorPowerOddSum,tensorPowerEvenSum]
  | succ n ih =>
    exact tensorEvenSum_oddSum_shift p E f _ _ c hE hf ih

/-- The tensor grading operator is the sum of the degrees of the letters. -/
def letterDegreeOperator (b : Basis ι K M) (g : ι → Fin 3) : Module.End K M :=
  b.constr K (fun i => (g i).val • b i)

omit [CharZero K] in
@[simp] theorem letterDegreeOperator_apply (b : Basis ι K M) (g : ι → Fin 3) (i : ι) :
    letterDegreeOperator b g (b i) = ((g i).val:K) • b i := by
  simp [letterDegreeOperator,Nat.cast_smul_eq_nsmul]

theorem tensorWordBasis_eigen (b : Basis ι K M) (g : ι → Fin 3) :
    ∀ n (w : Fin n → ι),
      tensorPowerEvenSum (letterDegreeOperator b g) n (tensorWordBasis b n w) =
        ((∑ i, (g (w i)).val : ℕ) : K) • tensorWordBasis b n w := by
  intro n
  induction n with
  | zero => simp [tensorPowerEvenSum]
  | succ n ih =>
    intro w
    simp only [tensorWordBasis_succ b n,Fin.sum_univ_succ]
    change (TensorProduct.map (letterDegreeOperator b g) LinearMap.id +
      TensorProduct.map LinearMap.id (tensorPowerEvenSum (letterDegreeOperator b g) n) :
      Module.End K (M ⊗[K] tensorPower K M n)) (b (w 0) ⊗ₜ[K] tensorWordBasis b n (Fin.tail w)) = _
    simp [TensorProduct.tmul_smul,← TensorProduct.smul_tmul',ih,Fin.tail,Nat.cast_add,add_smul]

theorem tensorWordBasis_coord_degree (b : Basis ι K M) (g : ι → Fin 3)
    {n : ℕ} (w : Fin n → ι) (x : tensorPower K M n) :
    (tensorWordBasis b n).coord w (tensorPowerEvenSum (letterDegreeOperator b g) n x) =
      ((∑ i, (g (w i)).val : ℕ) : K) * (tensorWordBasis b n).coord w x := by
  let B := tensorWordBasis b n
  have he :
      (B.coord w).comp (tensorPowerEvenSum (letterDegreeOperator b g) n) =
        ((∑ i, (g (w i)).val : ℕ) : K) • B.coord w := by
    apply B.ext
    intro v
    simp only [LinearMap.comp_apply,LinearMap.smul_apply,smul_eq_mul]
    change B.coord w (tensorPowerEvenSum (letterDegreeOperator b g) n (tensorWordBasis b n v)) = _
    rw [tensorWordBasis_eigen,map_smul]
    by_cases h : w=v
    · subst v
      rfl
    · simp [B,Basis.coord,Ne.symm h,smul_eq_mul]
  exact DFunLike.congr_fun he x

/-- A homogeneous tensor is the sum of its basis words of the specified
total degree. -/
theorem tensorWordDegree_of_eigen (b : Basis ι K M) (g : ι → Fin 3)
    {n k : ℕ} {x : tensorPower K M n}
    (hx : tensorPowerEvenSum (letterDegreeOperator b g) n x = (k:K) • x) :
    x ∈ tensorWordDegree b g n k := by
  let B := tensorWordBasis b n
  have hsum : Finsupp.linearCombination K B (B.repr x) = x := by
    rw [← B.repr_symm_apply,LinearEquiv.symm_apply_apply]
  rw [← hsum]
  change (B.repr x).sum (fun v c => c • B v) ∈ _
  unfold Finsupp.sum
  apply Submodule.sum_mem
  intro v h
  apply Submodule.smul_mem
  apply Submodule.subset_span
  have hcoord := tensorWordBasis_coord_degree b g v x
  rw [hx,map_smul,smul_eq_mul] at hcoord
  have hn : (tensorWordBasis b n).coord v x ≠ 0 := Finsupp.mem_support_iff.mp h
  have hd : k = ∑ i, (g (v i)).val := Nat.cast_injective (mul_right_cancel₀ hn hcoord)
  exact ⟨⟨v,hd.symm⟩,rfl⟩


/-- Tensor words have nonnegative degree, so the grading operator has
no eigenvector of eigenvalue -1. -/
theorem tensorWordDegree_neg_one_eq_zero (b : Basis ι K M) (g : ι → Fin 3)
    {n : ℕ} {x : tensorPower K M n}
    (h : tensorPowerEvenSum (letterDegreeOperator b g) n x = -x) : x=0 := by
  apply (tensorWordBasis b n).forall_coord_eq_zero_iff.mp
  intro w
  have he := tensorWordBasis_coord_degree b g w x
  rw [h,map_neg] at he
  have hcast : (((∑ i, (g (w i)).val : ℕ) : K)+1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (∑ i, (g (w i)).val)
  have h₀ :
      (((∑ i, (g (w i)).val : ℕ) : K)+1) * (tensorWordBasis b n).coord w x = 0 := by
    linear_combination -he
  exact (mul_eq_zero.mp h₀).resolve_left hcast

end
end Foulkes.MarkedBinary
