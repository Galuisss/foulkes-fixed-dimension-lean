import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Tactic

namespace Foulkes.MarkedBinary

open TensorProduct
open scoped TensorProduct
noncomputable section

variable {K M N : Type*} [CommRing K] [AddCommGroup M] [AddCommGroup N]
variable [Module K M] [Module K N]

/-- The parity operator on a tensor product. -/
def tensorParity (p : Module.End K M) (q : Module.End K N) : Module.End K (M ⊗[K] N) :=
  TensorProduct.map p q

/-- The tensor sum of two odd operators. -/
def tensorOddSum (p : Module.End K M) (f : Module.End K M) (g : Module.End K N) :
    Module.End K (M ⊗[K] N) :=
  TensorProduct.map f LinearMap.id + TensorProduct.map p g

@[simp] theorem tensorParity_tmul (p : Module.End K M) (q : Module.End K N) (x : M) (y : N) :
    tensorParity p q (x ⊗ₜ[K] y) = p x ⊗ₜ[K] q y := by
  simp [tensorParity]

@[simp] theorem tensorOddSum_tmul (p f : Module.End K M) (g : Module.End K N) (x : M) (y : N) :
    tensorOddSum p f g (x ⊗ₜ[K] y) = f x ⊗ₜ[K] y + p x ⊗ₜ[K] g y := by
  simp [tensorOddSum]

theorem tensorOddSum_parity (p f : Module.End K M) (q g : Module.End K N)
    (hf : ∀ x, f (p x) = -p (f x)) (hg : ∀ y, g (q y) = -q (g y)) :
    (tensorOddSum p f g).comp (tensorParity p q) =
      -(tensorParity p q).comp (tensorOddSum p f g) := by
  apply TensorProduct.ext'
  intro x y
  simp [hf,hg,TensorProduct.neg_tmul,TensorProduct.tmul_neg,add_comm]

theorem tensorOddSum_squared_zero (p f : Module.End K M) (g : Module.End K N)
    (hf : ∀ x, f (p x) = -p (f x)) (hff : ∀ x, f (f x) = 0) (hgg : ∀ y, g (g y) = 0) :
    (tensorOddSum p f g).comp (tensorOddSum p f g) = 0 := by
  apply TensorProduct.ext'
  intro x y
  simp [hf,hff,hgg,TensorProduct.neg_tmul]

/-- The mixed terms cancel in the anticommutator of tensor sums of odd
operators. -/
theorem tensorOddSum_anticommutator (p f h : Module.End K M) (g k : Module.End K N)
    (hp : ∀ x, p (p x) = x)
    (hf : ∀ x, f (p x) = -p (f x)) (hh : ∀ x, h (p x) = -p (h x)) :
    (tensorOddSum p f g).comp (tensorOddSum p h k) +
        (tensorOddSum p h k).comp (tensorOddSum p f g) =
      TensorProduct.map (f.comp h + h.comp f) LinearMap.id +
        TensorProduct.map LinearMap.id (g.comp k + k.comp g) := by
  apply TensorProduct.ext'
  intro x y
  simp [hp,hf,hh,TensorProduct.neg_tmul,TensorProduct.add_tmul,TensorProduct.tmul_add]
  abel

/-- The signed interchange of two graded tensor factors. -/
def signedTensorSwap [Invertible (2 : K)] (p : Module.End K M) (q : Module.End K N) :
    (M ⊗[K] N) →ₗ[K] (N ⊗[K] M) :=
  (⅟ (2 : K)) • ((TensorProduct.map LinearMap.id LinearMap.id +
    TensorProduct.map q LinearMap.id + TensorProduct.map LinearMap.id p -
    TensorProduct.map q p).comp (TensorProduct.comm K M N).toLinearMap)

@[simp] theorem signedTensorSwap_tmul [Invertible (2 : K)] (p : Module.End K M) (q : Module.End K N)
    (x : M) (y : N) :
    signedTensorSwap p q (x ⊗ₜ[K] y) =
      (⅟ (2 : K)) • (y ⊗ₜ[K] x + q y ⊗ₜ[K] x + y ⊗ₜ[K] p x - q y ⊗ₜ[K] p x) := by
  simp [signedTensorSwap]

/-- The signed interchange commutes with the homological tensor differential,
and with any other tensor sum of odd operators. -/
theorem signedTensorSwap_tensorOddSum [Invertible (2 : K)]
    (p f : Module.End K M) (q g : Module.End K N)
    (hp : ∀ x, p (p x) = x) (hq : ∀ y, q (q y) = y)
    (hf : ∀ x, f (p x) = -p (f x)) (hg : ∀ y, g (q y) = -q (g y)) :
    (signedTensorSwap p q).comp (tensorOddSum p f g) =
      (tensorOddSum q g f).comp (signedTensorSwap p q) := by
  apply TensorProduct.ext'
  intro x y
  simp [hp,hq,hf,hg,TensorProduct.neg_tmul,TensorProduct.tmul_neg]
  rw [← smul_add]
  congr 1
  abel

end
end Foulkes.MarkedBinary
