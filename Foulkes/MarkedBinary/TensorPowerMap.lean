import Foulkes.MarkedBinary.TensorMultilinear

namespace Foulkes.MarkedBinary

open Module TensorProduct
open scoped TensorProduct
noncomputable section

variable {K M N P : Type} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]

/-- Apply a linear map to every factor of a tensor power. -/
def tensorPowerLinear (f : M →ₗ[K] N) : ∀ n, tensorPower K M n →ₗ[K] tensorPower K N n
  | 0 => LinearMap.id
  | n+1 => TensorProduct.map f (tensorPowerLinear f n)

@[simp] theorem tensorPowerLinear_pure (f : M →ₗ[K] N) :
    ∀ n (x : Fin n → M), tensorPowerLinear f n (pureTensor n x) = pureTensor n (f ∘ x) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    change TensorProduct.map f (tensorPowerLinear f n) (x 0 ⊗ₜ[K] pureTensor n (Fin.tail x)) =
      f (x 0) ⊗ₜ[K] pureTensor n (Fin.tail (f ∘ x))
    rw [TensorProduct.map_tmul,ih]
    rfl

theorem tensorPowerLinear_comp (f : M →ₗ[K] N) (g : N →ₗ[K] P) (n : ℕ) :
    tensorPowerLinear (g.comp f) n = (tensorPowerLinear g n).comp (tensorPowerLinear f n) := by
  apply tensorPowerLift_ext
  intro x
  simp [Function.comp_def]

theorem tensorPowerLinear_id (n : ℕ) :
    tensorPowerLinear (LinearMap.id : Module.End K M) n = LinearMap.id := by
  apply tensorPowerLift_ext
  intro x
  simp

theorem tensorPowerLift_comp_tensorPowerLinear (f : M →ₗ[K] N) {n : ℕ}
    (g : MultilinearMap K (fun _ : Fin n => N) P) :
    (tensorPowerLift n g).comp (tensorPowerLinear f n) =
      tensorPowerLift n (g.compLinearMap (fun _ => f)) := by
  apply tensorPowerLift_ext
  intro x
  simp [Function.comp_def]


theorem tensorPowerLinear_eq_tensorPowerMap (f : Module.End K M) (n : ℕ) :
    tensorPowerLinear f n = tensorPowerMap f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tensorPowerLinear,tensorPowerMap,ih]

theorem tensorPowerEvenSum_comp_tensorPowerLinear_zero (f : M →ₗ[K] N)
    (E : Module.End K N) (hE : E.comp f=0) (n : ℕ) :
    (tensorPowerEvenSum E n).comp (tensorPowerLinear f n)=0 := by
  induction n with
  | zero => simp [tensorPowerEvenSum]
  | succ n ih =>
    apply TensorProduct.ext'
    intro x y
    change (TensorProduct.map E LinearMap.id +
        TensorProduct.map LinearMap.id (tensorPowerEvenSum E n) : Module.End K (N ⊗[K] tensorPower K N n))
      (TensorProduct.map f (tensorPowerLinear f n) (x ⊗ₜ[K] y)) = 0
    have h₁ := DFunLike.congr_fun hE x
    have h₂ := DFunLike.congr_fun ih y
    simp only [LinearMap.comp_apply,LinearMap.zero_apply] at h₁ h₂
    simp [h₁,h₂]


theorem tensorPowerLinear_comp_oddSum_zero (f : M →ₗ[K] N) (p d : Module.End K M)
    (hd : f.comp d=0) (n : ℕ) :
    (tensorPowerLinear f n).comp (tensorPowerOddSum p d n)=0 := by
  induction n with
  | zero => simp [tensorPowerOddSum]
  | succ n ih =>
    apply TensorProduct.ext'
    intro x y
    change TensorProduct.map f (tensorPowerLinear f n)
      (tensorOddSum p d (tensorPowerOddSum p d n) (x ⊗ₜ[K] y)) = 0
    have h₁ := DFunLike.congr_fun hd x
    have h₂ := DFunLike.congr_fun ih y
    simp only [LinearMap.comp_apply,LinearMap.zero_apply] at h₁ h₂
    simp [h₁,h₂]

section Swap

variable [Invertible (2 : K)]

private theorem signedTensorSwap_map (p : Module.End K M) (q : Module.End K N)
    (f : M →ₗ[K] N) (hf : ∀ x, f (p x) = q (f x)) :
    (signedTensorSwap q q).comp (TensorProduct.map f f) =
      (TensorProduct.map f f).comp (signedTensorSwap p p) := by
  apply TensorProduct.ext'
  intro x y
  simp [hf]

private theorem tensorFrontSwap_map {M' N' : Type} [AddCommGroup M'] [Module K M']
    [AddCommGroup N'] [Module K N'] (p : Module.End K M) (q : Module.End K N)
    (f : M →ₗ[K] N) (g : M' →ₗ[K] N') (hf : ∀ x, f (p x) = q (f x)) :
    (tensorFrontSwap q).comp (TensorProduct.map f (TensorProduct.map f g)) =
      (TensorProduct.map f (TensorProduct.map f g)).comp (tensorFrontSwap p) := by
  let a := TensorProduct.assoc K M M M'
  let b := TensorProduct.assoc K N N N'
  let F := TensorProduct.map f (TensorProduct.map f g)
  let F' := TensorProduct.map (TensorProduct.map f f) g
  have h₁ (x : (M ⊗[K] M) ⊗[K] M') : F (a x) = b (F' x) := by
    have he : F.comp a.toLinearMap = b.toLinearMap.comp F' := by
      apply TensorProduct.ext_threefold
      intro x y z
      simp [F,F',a,b]
    exact DFunLike.congr_fun he x
  have h₂ (x : (M ⊗[K] M) ⊗[K] M') :
      TensorProduct.map (signedTensorSwap q q) LinearMap.id (F' x) =
        F' (TensorProduct.map (signedTensorSwap p p) LinearMap.id x) := by
    have h : (TensorProduct.map (signedTensorSwap q q) LinearMap.id).comp F' =
        F'.comp (TensorProduct.map (signedTensorSwap p p) LinearMap.id) := by
      apply TensorProduct.ext'
      intro x y
      have he := DFunLike.congr_fun (signedTensorSwap_map p q f hf) x
      simp only [LinearMap.comp_apply] at he
      simp [F',he]
    exact DFunLike.congr_fun h x
  apply LinearMap.ext
  intro x
  obtain ⟨x,rfl⟩ := a.surjective x
  change b (TensorProduct.map (signedTensorSwap q q) LinearMap.id (b.symm (F (a x)))) =
    F (a (TensorProduct.map (signedTensorSwap p p) LinearMap.id (a.symm (a x))))
  rw [h₁,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,h₂,h₁]

theorem tensorAdjacentSwap_tensorPowerLinear (p : Module.End K M) (q : Module.End K N)
    (f : M →ₗ[K] N) (hf : ∀ x, f (p x) = q (f x)) :
    ∀ n (i : Fin n), (tensorAdjacentSwap q n i).comp (tensorPowerLinear f (n+1)) =
      (tensorPowerLinear f (n+1)).comp (tensorAdjacentSwap p n i) := by
  intro n
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact tensorFrontSwap_map p q f _ hf
    · change (TensorProduct.map LinearMap.id (tensorAdjacentSwap q n j)).comp
          (TensorProduct.map f (tensorPowerLinear f (n+1))) =
        (TensorProduct.map f (tensorPowerLinear f (n+1))).comp
          (TensorProduct.map LinearMap.id (tensorAdjacentSwap p n j))
      apply TensorProduct.ext'
      intro x y
      have he := DFunLike.congr_fun (ih j) y
      simp only [LinearMap.comp_apply] at he
      simp [he]


private theorem mem_gradedAlternatingTensors_apply (p : Module.End K M) (n : ℕ)
    (x : tensorPower K M (n+1)) :
    x ∈ gradedAlternatingTensors p n ↔ ∀ i, tensorAdjacentSwap p n i x = -x :=
  Iff.rfl

theorem tensorPowerLinear_mem_alternating (p : Module.End K M) (q : Module.End K N)
    (f : M →ₗ[K] N) (hf : ∀ x, f (p x) = q (f x)) (n : ℕ)
    (x : tensorPower K M (n+1)) (hx : x ∈ gradedAlternatingTensors p n) :
    tensorPowerLinear f (n+1) x ∈ gradedAlternatingTensors q n := by
  intro i
  have he := DFunLike.congr_fun (tensorAdjacentSwap_tensorPowerLinear p q f hf n i) x
  simp only [LinearMap.comp_apply] at he
  rw [he,((mem_gradedAlternatingTensors_apply p n x).mp hx) i,map_neg]

end Swap
end
end Foulkes.MarkedBinary
