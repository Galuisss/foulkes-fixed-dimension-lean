import Foulkes.MarkedBinary.TensorContraction
import Mathlib.LinearAlgebra.Multilinear.Curry

namespace Foulkes.MarkedBinary

open Module TensorProduct
open scoped TensorProduct
noncomputable section

variable {K M N : Type} [CommRing K] [AddCommGroup M] [Module K M]
variable [AddCommGroup N] [Module K N]

def pureTensor : ∀ n, (Fin n → M) → tensorPower K M n
  | 0, _ => 1
  | n+1, x => x 0 ⊗ₜ[K] pureTensor n (Fin.tail x)

/-- A multilinear function gives a linear map on the right-associated
tensor power. -/
def tensorPowerLift : ∀ n, MultilinearMap K (fun _ : Fin n => M) N →ₗ[K]
    (tensorPower K M n →ₗ[K] N)
  | 0 =>
    { toFun := fun f => LinearMap.smulRight LinearMap.id (f Fin.elim0)
      map_add' := by intro f g; ext; simp [smul_add]
      map_smul' := by intro a f; ext; simp [smul_comm] }
  | n+1 =>
    { toFun := fun f => TensorProduct.lift ((tensorPowerLift n).comp f.curryLeft)
      map_add' := by
        intro f g
        apply TensorProduct.ext'
        intro x y
        have hx : (f+g).curryLeft x = f.curryLeft x + g.curryLeft x := by ext; rfl
        simp [hx]
      map_smul' := by
        intro a f
        apply TensorProduct.ext'
        intro x y
        have hx : (a • f).curryLeft x = a • f.curryLeft x := by ext; rfl
        simp [hx] }

@[simp] theorem tensorPowerLift_pureTensor :
    ∀ n (f : MultilinearMap K (fun _ : Fin n => M) N) (x : Fin n → M),
      tensorPowerLift n f (pureTensor n x) = f x := by
  intro n
  induction n with
  | zero =>
    intro f x
    have he : x = Fin.elim0 := funext (fun i => i.elim0)
    simp [tensorPowerLift,pureTensor,he]
  | succ n ih =>
    intro f x
    change TensorProduct.lift ((tensorPowerLift n).comp f.curryLeft)
      (x 0 ⊗ₜ[K] pureTensor n (Fin.tail x)) = f x
    rw [TensorProduct.lift.tmul,LinearMap.comp_apply,ih,MultilinearMap.curryLeft_apply,
      Fin.cons_self_tail]


private theorem tensorPowerLift_consLinear {n : ℕ}
    (f : MultilinearMap K (fun _ : Fin (n+1) => M) N) (x : M) :
    (tensorPowerLift (n+1) f).comp (TensorProduct.mk K M (tensorPower K M n) x) =
      tensorPowerLift n (f.curryLeft x) := by
  apply LinearMap.ext
  intro y
  change TensorProduct.lift ((tensorPowerLift n).comp f.curryLeft) (x ⊗ₜ[K] y) = _
  rw [TensorProduct.lift.tmul,LinearMap.comp_apply]

/-- Pure tensors span every tensor power. -/
theorem span_pureTensor (n : ℕ) :
    Submodule.span K (Set.range (pureTensor (K:=K) (M:=M) n)) = ⊤ := by
  induction n with
  | zero =>
    apply top_unique
    intro k _
    change k ∈ Submodule.span K (Set.range (pureTensor (K:=K) (M:=M) 0))
    have h : (1:K) ∈ Submodule.span K (Set.range (pureTensor (K:=K) (M:=M) 0)) :=
      Submodule.subset_span ⟨Fin.elim0,rfl⟩
    simpa only [smul_eq_mul,mul_one] using Submodule.smul_mem _ k h
  | succ n ih =>
    apply top_unique
    intro z hz
    clear hz
    change z ∈ Submodule.span K (Set.range (pureTensor (K:=K) (M:=M) (n+1)))
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => exact Submodule.add_mem _ hz hw
    | tmul x y =>
      have hy : y ∈ Submodule.span K (Set.range (pureTensor (K:=K) (M:=M) n)) := by
        rw [ih]
        trivial
      refine Submodule.span_induction (p:=fun q _ => x ⊗ₜ[K] q ∈
        Submodule.span K (Set.range (pureTensor (K:=K) (M:=M) (n+1)))) ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨u,rfl⟩
        apply Submodule.subset_span
        refine ⟨Fin.cons x u,?_⟩
        simp [pureTensor]
      · rw [TensorProduct.tmul_zero]
        exact Submodule.zero_mem _
      · intro u v _ _ hu hv
        rw [TensorProduct.tmul_add]
        exact Submodule.add_mem _ hu hv
      · intro c v _ hv
        rw [TensorProduct.tmul_smul]
        exact Submodule.smul_mem _ _ hv

theorem tensorPowerLift_ext {n : ℕ} {f g : tensorPower K M n →ₗ[K] N}
    (h : ∀ x : Fin n → M, f (pureTensor n x) = g (pureTensor n x)) : f=g := by
  apply LinearMap.ext
  intro z
  have hz : z ∈ Submodule.span K (Set.range (pureTensor (K:=K) (M:=M) n)) := by
    rw [span_pureTensor]
    trivial
  refine Submodule.span_induction (p:=fun q _ => f q=g q) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨x,rfl⟩
    exact h x
  · simp
  · intro x y _ _ hx hy
    simp only [map_add,hx,hy]
  · intro c x _ hx
    simp only [map_smul,hx]

theorem tensorPowerLift_comp_oddSum_eq_zero (p d : Module.End K M) :
    ∀ n (f : MultilinearMap K (fun _ : Fin n => M) N),
      (∀ (x : Fin n → M) (i : Fin n) (y : M), f (Function.update x i (d y))=0) →
      (tensorPowerLift n f).comp (tensorPowerOddSum p d n)=0 := by
  intro n
  induction n with
  | zero => intro f _; simp [tensorPowerOddSum]
  | succ n ih =>
    intro f hf
    apply tensorPowerLift_ext
    intro w
    change tensorPowerLift (n+1) f
      (tensorOddSum p d (tensorPowerOddSum p d n) (w 0 ⊗ₜ[K] pureTensor n (Fin.tail w))) = 0
    rw [tensorOddSum_tmul,map_add]
    have hleft : tensorPowerLift (n+1) f (d (w 0) ⊗ₜ[K] pureTensor n (Fin.tail w)) = 0 := by
      change tensorPowerLift (n+1) f (pureTensor (n+1) (Fin.cons (d (w 0)) (Fin.tail w))) = 0
      rw [tensorPowerLift_pureTensor,← Fin.update_cons_zero,Fin.cons_self_tail]
      exact hf w 0 (w 0)
    have hright : tensorPowerLift (n+1) f (p (w 0) ⊗ₜ[K]
        tensorPowerOddSum p d n (pureTensor n (Fin.tail w))) = 0 := by
      have h : ∀ (x : Fin n → M) (i : Fin n) (y : M),
          f.curryLeft (p (w 0)) (Function.update x i (d y)) = 0 := by
        intro x i y
        rw [MultilinearMap.curryLeft_apply,Fin.cons_update]
        exact hf _ _ _
      have he := DFunLike.congr_fun (ih _ h) (pureTensor n (Fin.tail w))
      rw [← tensorPowerLift_consLinear] at he
      exact he
    rw [hleft,hright,add_zero]

end
end Foulkes.MarkedBinary
