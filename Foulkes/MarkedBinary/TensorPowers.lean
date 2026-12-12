import Foulkes.MarkedBinary.TensorDifferential
import Mathlib.Algebra.Category.ModuleCat.Basic

namespace Foulkes.MarkedBinary

open TensorProduct
open scoped TensorProduct
noncomputable section

variable (K M : Type) [CommRing K] [AddCommGroup M] [Module K M]

@[reducible] private def tensorPowerObj : ℕ → ModuleCat K
  | 0 => ModuleCat.of K K
  | n+1 => ModuleCat.of K (M ⊗[K] (tensorPowerObj n))

/-- Right-associated tensor powers, including the degree-zero scalar factor. -/
abbrev tensorPower (n : ℕ) : Type := tensorPowerObj K M n

variable {K M}

def tensorPowerParity (p : Module.End K M) : ∀ n, Module.End K (tensorPower K M n)
  | 0 => LinearMap.id
  | n+1 => tensorParity p (tensorPowerParity p n)

def tensorPowerOddSum (p d : Module.End K M) : ∀ n, Module.End K (tensorPower K M n)
  | 0 => 0
  | n+1 => tensorOddSum p d (tensorPowerOddSum p d n)

theorem tensorPowerParity_involution (p : Module.End K M) (hp : ∀ x, p (p x) = x) (n : ℕ) :
    (tensorPowerParity p n).comp (tensorPowerParity p n) = LinearMap.id := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (tensorParity p (tensorPowerParity p n)).comp
      (tensorParity p (tensorPowerParity p n)) = LinearMap.id
    apply TensorProduct.ext'
    intro x y
    have hy := DFunLike.congr_fun ih y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hy
    simp [hp,hy]

theorem tensorPowerOddSum_parity (p d : Module.End K M) (hd : ∀ x, d (p x) = -p (d x)) (n : ℕ) :
    (tensorPowerOddSum p d n).comp (tensorPowerParity p n) =
      -(tensorPowerParity p n).comp (tensorPowerOddSum p d n) := by
  induction n with
  | zero => simp [tensorPowerOddSum]
  | succ n ih =>
    change (tensorOddSum p d (tensorPowerOddSum p d n)).comp (tensorParity p (tensorPowerParity p n)) =
      -(tensorParity p (tensorPowerParity p n)).comp (tensorOddSum p d (tensorPowerOddSum p d n))
    exact tensorOddSum_parity _ _ _ _ hd (fun y => DFunLike.congr_fun ih y)

theorem tensorPowerOddSum_squared_zero (p d : Module.End K M) (hp : ∀ x, d (p x) = -p (d x))
    (hd : ∀ x, d (d x) = 0) (n : ℕ) :
    (tensorPowerOddSum p d n).comp (tensorPowerOddSum p d n) = 0 := by
  induction n with
  | zero => simp [tensorPowerOddSum]
  | succ n ih =>
    change (tensorOddSum p d (tensorPowerOddSum p d n)).comp
        (tensorOddSum p d (tensorPowerOddSum p d n)) = 0
    exact tensorOddSum_squared_zero _ _ _ hp hd (fun y => DFunLike.congr_fun ih y)

section Swap

variable {N : Type*} [AddCommGroup N] [Module K N] [Invertible (2 : K)]

/-- Signed swap on the first two factors of a right-associated tensor product. -/
def tensorFrontSwap (p : Module.End K M) : Module.End K (M ⊗[K] (M ⊗[K] N)) :=
  (TensorProduct.assoc K M M N).toLinearMap.comp
    ((TensorProduct.map (signedTensorSwap p p) LinearMap.id).comp
      (TensorProduct.assoc K M M N).symm.toLinearMap)

theorem signedTensorSwap_parity (p : Module.End K M) (hp : ∀ x, p (p x) = x) :
    (signedTensorSwap p p).comp (tensorParity p p) =
      (tensorParity p p).comp (signedTensorSwap p p) := by
  apply TensorProduct.ext'
  intro x y
  simp [hp,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]

omit [Invertible (2 : K)] in
private theorem tensorParity_assoc (p : Module.End K M) (q : Module.End K N)
    (a : (M ⊗[K] M) ⊗[K] N) :
    TensorProduct.assoc K M M N (tensorParity (tensorParity p p) q a) =
      tensorParity p (tensorParity p q) (TensorProduct.assoc K M M N a) := by
  have h : (TensorProduct.assoc K M M N).toLinearMap.comp (tensorParity (tensorParity p p) q) =
      (tensorParity p (tensorParity p q)).comp (TensorProduct.assoc K M M N).toLinearMap := by
    apply TensorProduct.ext_threefold
    intro x y z
    simp
  exact DFunLike.congr_fun h a

omit [Invertible (2 : K)] in
private theorem tensorOddSum_assoc (p d : Module.End K M) (g : Module.End K N)
    (a : (M ⊗[K] M) ⊗[K] N) :
    TensorProduct.assoc K M M N (tensorOddSum (tensorParity p p) (tensorOddSum p d d) g a) =
      tensorOddSum p d (tensorOddSum p d g) (TensorProduct.assoc K M M N a) := by
  have h : (TensorProduct.assoc K M M N).toLinearMap.comp
      (tensorOddSum (tensorParity p p) (tensorOddSum p d d) g) =
      (tensorOddSum p d (tensorOddSum p d g)).comp (TensorProduct.assoc K M M N).toLinearMap := by
    apply TensorProduct.ext_threefold
    intro x y z
    simp [TensorProduct.add_tmul,TensorProduct.tmul_add,add_assoc]
  exact DFunLike.congr_fun h a

private theorem mapSwap_commutes_parity (p : Module.End K M) (q : Module.End K N)
    (hp : ∀ x, p (p x) = x) (a : (M ⊗[K] M) ⊗[K] N) :
    TensorProduct.map (signedTensorSwap p p) LinearMap.id (tensorParity (tensorParity p p) q a) =
      tensorParity (tensorParity p p) q (TensorProduct.map (signedTensorSwap p p) LinearMap.id a) := by
  have h : (TensorProduct.map (signedTensorSwap p p) LinearMap.id).comp
        (tensorParity (tensorParity p p) q) =
      (tensorParity (tensorParity p p) q).comp (TensorProduct.map (signedTensorSwap p p) LinearMap.id) := by
    apply TensorProduct.ext'
    intro x y
    have hx := DFunLike.congr_fun (signedTensorSwap_parity p hp) x
    simp only [LinearMap.comp_apply] at hx
    simp [hx]
  exact DFunLike.congr_fun h a

private theorem mapSwap_commutes_oddSum (p d : Module.End K M) (g : Module.End K N)
    (hp : ∀ x, p (p x) = x) (hd : ∀ x, d (p x) = -p (d x))
    (a : (M ⊗[K] M) ⊗[K] N) :
    TensorProduct.map (signedTensorSwap p p) LinearMap.id
        (tensorOddSum (tensorParity p p) (tensorOddSum p d d) g a) =
      tensorOddSum (tensorParity p p) (tensorOddSum p d d) g
        (TensorProduct.map (signedTensorSwap p p) LinearMap.id a) := by
  have h : (TensorProduct.map (signedTensorSwap p p) LinearMap.id).comp
        (tensorOddSum (tensorParity p p) (tensorOddSum p d d) g) =
      (tensorOddSum (tensorParity p p) (tensorOddSum p d d) g).comp
        (TensorProduct.map (signedTensorSwap p p) LinearMap.id) := by
    apply TensorProduct.ext'
    intro x y
    have hx := DFunLike.congr_fun (signedTensorSwap_parity p hp) x
    have hy := DFunLike.congr_fun (signedTensorSwap_tensorOddSum p d p d hp hp hd hd) x
    simp only [LinearMap.comp_apply] at hx hy
    simp [hx,hy]
  exact DFunLike.congr_fun h a

theorem tensorFrontSwap_parity (p : Module.End K M) (q : Module.End K N)
    (hp : ∀ x, p (p x) = x) :
    (tensorFrontSwap p).comp (tensorParity p (tensorParity p q)) =
      (tensorParity p (tensorParity p q)).comp (tensorFrontSwap p) := by
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := (TensorProduct.assoc K M M N).surjective x
  change TensorProduct.assoc K M M N
    (TensorProduct.map (signedTensorSwap p p) LinearMap.id
      ((TensorProduct.assoc K M M N).symm (tensorParity p (tensorParity p q)
        (TensorProduct.assoc K M M N a)))) =
    tensorParity p (tensorParity p q) (TensorProduct.assoc K M M N
      (TensorProduct.map (signedTensorSwap p p) LinearMap.id
        ((TensorProduct.assoc K M M N).symm (TensorProduct.assoc K M M N a))))
  rw [← tensorParity_assoc, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    mapSwap_commutes_parity p q hp, tensorParity_assoc]

theorem tensorFrontSwap_tensorOddSum (p d : Module.End K M) (g : Module.End K N)
    (hp : ∀ x, p (p x) = x) (hd : ∀ x, d (p x) = -p (d x)) :
    (tensorFrontSwap p).comp (tensorOddSum p d (tensorOddSum p d g)) =
      (tensorOddSum p d (tensorOddSum p d g)).comp (tensorFrontSwap p) := by
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := (TensorProduct.assoc K M M N).surjective x
  change TensorProduct.assoc K M M N
    (TensorProduct.map (signedTensorSwap p p) LinearMap.id
      ((TensorProduct.assoc K M M N).symm (tensorOddSum p d (tensorOddSum p d g)
        (TensorProduct.assoc K M M N a)))) =
    tensorOddSum p d (tensorOddSum p d g) (TensorProduct.assoc K M M N
      (TensorProduct.map (signedTensorSwap p p) LinearMap.id
        ((TensorProduct.assoc K M M N).symm (TensorProduct.assoc K M M N a))))
  rw [← tensorOddSum_assoc, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    mapSwap_commutes_oddSum p d g hp hd, tensorOddSum_assoc]

/-- Each adjacent transposition acts by the Koszul sign rule. -/
def tensorAdjacentSwap (p : Module.End K M) : ∀ n, Fin n → Module.End K (tensorPower K M (n+1))
  | 0, i => i.elim0
  | n+1, i => Fin.cases (tensorFrontSwap p)
      (fun j => TensorProduct.map LinearMap.id (tensorAdjacentSwap p n j)) i

theorem tensorAdjacentSwap_parity (p : Module.End K M) (hp : ∀ x, p (p x) = x) :
    ∀ n (i : Fin n), (tensorAdjacentSwap p n i).comp (tensorPowerParity p (n+1)) =
      (tensorPowerParity p (n+1)).comp (tensorAdjacentSwap p n i) := by
  intro n
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact tensorFrontSwap_parity p _ hp
    · change (TensorProduct.map LinearMap.id (tensorAdjacentSwap p n j)).comp
          (tensorParity p (tensorPowerParity p (n+1))) =
          (tensorParity p (tensorPowerParity p (n+1))).comp
            (TensorProduct.map LinearMap.id (tensorAdjacentSwap p n j))
      apply TensorProduct.ext'
      intro x y
      have hy := DFunLike.congr_fun (ih j) y
      simp only [LinearMap.comp_apply] at hy
      simp [hy]

theorem tensorAdjacentSwap_tensorOddSum (p d : Module.End K M)
    (hp : ∀ x, p (p x) = x) (hd : ∀ x, d (p x) = -p (d x)) :
    ∀ n (i : Fin n), (tensorAdjacentSwap p n i).comp (tensorPowerOddSum p d (n+1)) =
      (tensorPowerOddSum p d (n+1)).comp (tensorAdjacentSwap p n i) := by
  intro n
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact tensorFrontSwap_tensorOddSum p d _ hp hd
    · change (TensorProduct.map LinearMap.id (tensorAdjacentSwap p n j)).comp
          (tensorOddSum p d (tensorPowerOddSum p d (n+1))) =
          (tensorOddSum p d (tensorPowerOddSum p d (n+1))).comp
            (TensorProduct.map LinearMap.id (tensorAdjacentSwap p n j))
      apply TensorProduct.ext'
      intro x y
      have hy := DFunLike.congr_fun (ih j) y
      simp only [LinearMap.comp_apply] at hy
      simp [hy]

end Swap
end
end Foulkes.MarkedBinary
