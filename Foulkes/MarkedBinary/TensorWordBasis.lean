import Foulkes.MarkedBinary.TensorContraction
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.GroupTheory.Perm.Sign

namespace Foulkes.MarkedBinary

open TensorProduct Equiv Module
open scoped TensorProduct BigOperators Classical
noncomputable section

variable {K M ι : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
variable [Invertible (2 : K)]

/-- The pure tensor basis indexed by words over the original basis. -/
def tensorWordBasis (b : Basis ι K M) : ∀ n, Basis (Fin n → ι) K (tensorPower K M n)
  | 0 => Basis.singleton (Fin 0 → ι) K
  | n+1 => ((b.tensorProduct (tensorWordBasis b n)).reindex (Fin.consEquiv (fun _ => ι)))

omit [CharZero K] [Invertible (2 : K)] in
@[simp] theorem tensorWordBasis_succ (b : Basis ι K M) (n : ℕ) (w : Fin (n+1) → ι) :
    tensorWordBasis b (n+1) w = (b (w 0)) ⊗ₜ[K] (tensorWordBasis b n (Fin.tail w)) := by
  rw [tensorWordBasis,Basis.reindex_apply]
  exact Basis.tensorProduct_apply b (tensorWordBasis b n) _ _

def adjacentPerm {n : ℕ} (i : Fin n) : Equiv.Perm (Fin (n+1)) :=
  Equiv.swap i.castSucc i.succ

theorem adjacentPerm_involutive {n : ℕ} (i : Fin n) : Function.Involutive (adjacentPerm i) :=
  Equiv.swap_apply_self _ _

private theorem signedTensorSwap_on_basis {p : Module.End K M} (b : Basis ι K M) (g : ι → Fin 3)
    (hp : ∀ i, p (b i) = (-1:K)^((g i).val) • b i) (i j : ι) :
    signedTensorSwap p p ((b i) ⊗ₜ[K] (b j)) =
      (-1:K)^((g i).val * (g j).val) • ((b j) ⊗ₜ[K] (b i)) := by
  have h (a c : Fin 3) (x y : M) (hx : p x = (-1:K)^a.val • x)
      (hy : p y = (-1:K)^c.val • y) :
      signedTensorSwap p p (x ⊗ₜ[K] y) =
        (-1:K)^(a.val*c.val) • (y ⊗ₜ[K] x) := by
    rw [signedTensorSwap_tmul,hx,hy]
    have he :
        (⅟ (2:K))*(1+(-1:K)^c.val+(-1:K)^a.val-((-1:K)^c.val)*((-1:K)^a.val)) =
          (-1:K)^(a.val*c.val) := by
      fin_cases a <;> fin_cases c <;> norm_num [invOf_eq_inv]
    have hsum :
        y ⊗ₜ[K] x + (((-1:K)^c.val) • y) ⊗ₜ[K] x + y ⊗ₜ[K] (((-1:K)^a.val) • x) -
          (((-1:K)^c.val) • y) ⊗ₜ[K] (((-1:K)^a.val) • x) =
          (1+(-1:K)^c.val+(-1:K)^a.val-((-1:K)^c.val)*((-1:K)^a.val)) • (y ⊗ₜ[K] x) := by
      simp only [TensorProduct.smul_tmul',TensorProduct.tmul_smul,
        add_smul,sub_smul,one_smul,smul_smul]
      rw [mul_comm ((-1:K)^a.val) ((-1:K)^c.val)]
    rw [hsum,smul_smul,he]
  exact h (g i) (g j) (b i) (b j) (hp i) (hp j)

private theorem tail_adjacentPerm_zero {n : ℕ} (w : Fin (n+2) → ι) :
    Fin.tail (Fin.tail (w ∘ adjacentPerm (0 : Fin (n+1)))) = Fin.tail (Fin.tail w) := by
  funext i
  have h₁ : i.succ.succ ≠ (0 : Fin (n+1)).castSucc := by
    intro h
    have he := congrArg Fin.val h
    simp at he
  have h₂ : i.succ.succ ≠ (0 : Fin (n+1)).succ := by
    intro h
    have he := congrArg Fin.val h
    simp at he
  change w (Equiv.swap (0 : Fin (n+1)).castSucc (0 : Fin (n+1)).succ i.succ.succ) = _
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  rfl

private theorem tail_adjacentPerm_succ {n : ℕ} (w : Fin (n+2) → ι) (j : Fin n) :
    Fin.tail (w ∘ adjacentPerm j.succ) = Fin.tail w ∘ adjacentPerm j := by
  funext i
  change w (Equiv.swap j.succ.castSucc j.succ.succ i.succ) =
    w ((Equiv.swap j.castSucc j.succ i).succ)
  rw [show j.succ.castSucc = j.castSucc.succ by rfl]
  by_cases h : i = j.castSucc
  · subst i
    rw [Equiv.swap_apply_left,Equiv.swap_apply_left]
  · by_cases h' : i = j.succ
    · subst i
      rw [Equiv.swap_apply_right,Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne h h',Equiv.swap_apply_of_ne_of_ne
          (fun h' => h (Fin.succ_inj.mp h')) (fun h'' => h' (Fin.succ_inj.mp h''))]

/-- An adjacent swap acts on a basis word by permuting the two letters and
applying their Koszul sign. -/
theorem tensorAdjacentSwap_wordBasis (p : Module.End K M) (b : Basis ι K M) (g : ι → Fin 3)
    (hp : ∀ i, p (b i) = (-1:K)^((g i).val) • b i) :
    ∀ n (i : Fin n) (w : Fin (n+1) → ι),
      tensorAdjacentSwap p n i (tensorWordBasis b (n+1) w) =
        (-1:K)^((g (w i.castSucc)).val*(g (w i.succ)).val) •
          tensorWordBasis b (n+1) (w ∘ adjacentPerm i) := by
  intro n
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro w
      rw [tensorWordBasis_succ,tensorWordBasis_succ,tensorWordBasis_succ,tensorWordBasis_succ,
        tail_adjacentPerm_zero]
      change tensorFrontSwap p (_ ⊗ₜ[K] (_ ⊗ₜ[K] _)) = _
      simp only [tensorFrontSwap,LinearMap.comp_apply,LinearEquiv.coe_coe,
        TensorProduct.assoc_symm_tmul,TensorProduct.map_tmul,LinearMap.id_apply]
      rw [signedTensorSwap_on_basis b g hp,← TensorProduct.smul_tmul',LinearEquiv.map_smul,
        TensorProduct.assoc_tmul]
      simp [Fin.tail,Function.comp_apply,adjacentPerm]
    · intro w
      simp only [tensorWordBasis_succ b (n+1),tail_adjacentPerm_succ]
      change TensorProduct.map LinearMap.id (tensorAdjacentSwap p n j) (_ ⊗ₜ[K] _) = _
      rw [TensorProduct.map_tmul,LinearMap.id_apply,ih j,TensorProduct.tmul_smul]
      have h₁ : (0 : Fin (n+2)) ≠ j.succ.castSucc := by
        intro h
        have he := congrArg Fin.val h
        simp at he
      have h₂ : (0 : Fin (n+2)) ≠ j.succ.succ := by
        intro h
        have he := congrArg Fin.val h
        simp at he
      simp only [Fin.tail,Function.comp_apply,adjacentPerm]
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      rfl

/-- The tensor words of a fixed total degree span its graded part. -/
def tensorWordDegree (b : Basis ι K M) (g : ι → Fin 3) (n k : ℕ) :
    Submodule K (tensorPower K M n) :=
  Submodule.span K (Set.range fun w : {w : Fin n → ι // (∑ i, (g (w i)).val) = k} =>
    tensorWordBasis b n w.val)

end
end Foulkes.MarkedBinary
