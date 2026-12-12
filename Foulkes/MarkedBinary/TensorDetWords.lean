import Foulkes.MarkedBinary.TensorMultilinear
import Foulkes.MarkedBinary.TensorAlternatingBound
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Foulkes.MarkedBinary
open Equiv Module
open scoped BigOperators Classical
noncomputable section

abbrev DetSpace (K : Type) (n : ℕ) := Fin (n+2) → K
abbrev DetWord (n : ℕ) := Fin (n+1) → Fin (n+2)
def detPairing (K : Type) [Field K] (n : ℕ) :
    tensorPower K (DetSpace K n) (n+1) →ₗ[K] (DetSpace K n →ₗ[K] K) :=
  tensorPowerLift (n+1) (Matrix.detRowAlternating (R:=K) (n:=Fin (n+2))).toMultilinearMap.curryRight

namespace DetDual
variable {K : Type} [Field K] [CharZero K] [Invertible (2:K)] {n : ℕ}

abbrev Alt (K : Type) [Field K] [CharZero K] [Invertible (2:K)] (n : ℕ) :=
  gradedAlternatingTensors (LinearMap.id : Module.End K (DetSpace K n)) n

abbrev std (K : Type) [Field K] (n : ℕ) := Pi.basisFun K (Fin (n+2))
abbrev B (K : Type) [Field K] (n : ℕ) := tensorWordBasis (std K n) (n+1)

theorem from_adjacent {P : Perm (Fin (n+1)) → Prop}
    (hs : ∀ i, P (adjacentPerm i)) (h1 : P 1)
    (hm : ∀ σ τ, P σ → P τ → P (σ*τ)) (σ : Perm (Fin (n+1))) : P σ := by
  have hσ : σ ∈ Submonoid.closure (Set.range (adjacentPerm (n:=n))) := by
    rw [show Submonoid.closure (Set.range (adjacentPerm (n:=n))) = ⊤ from Perm.mclosure_swap_castSucc_succ n]
    trivial
  refine Submonoid.closure_induction (motive:=fun τ _ => P τ) ?_ h1
    (fun a b _ _ ha hb => hm a b ha hb) hσ
  rintro _ ⟨i,rfl⟩
  exact hs i

theorem sign_adjacent (i : Fin n) : Perm.sign (adjacentPerm i) = -1 :=
  Perm.sign_swap (by intro he; have h := congrArg Fin.val he; simp at h)

theorem alt_coord (x : Alt K n) (σ : Perm (Fin (n+1))) (w : DetWord n) :
    (B K n).coord (w ∘ σ) x.val = ((σ.sign:ℤ):K) * (B K n).coord w x.val := by
  refine from_adjacent (P:=fun τ => ∀ v : DetWord n, (B K n).coord (v ∘ τ) x.val =
    ((τ.sign:ℤ):K) * (B K n).coord v x.val) ?_ ?_ ?_ σ w
  · intro i v
    have h := tensorAdjacentSwap_coord LinearMap.id (std K n) (fun _ => 0)
      (by intro; simp) i v x.val
    rw [x.property i,map_neg] at h
    simp only [Fin.val_zero,mul_zero,pow_zero,one_mul] at h
    rw [sign_adjacent]
    simpa using neg_eq_iff_eq_neg.mp h
  · intro v; simp
  · intro σ τ hσ hτ v
    rw [show v ∘ ⇑(σ*τ) = v ∘ σ ∘ τ from rfl,← Function.comp_assoc,hτ,hσ]
    simp [mul_assoc,mul_left_comm]

theorem coord_zero {x : Alt K n} {w : DetWord n} (hw : ¬Function.Injective w) :
    (B K n).coord w x.val = 0 := by
  unfold Function.Injective at hw
  push Not at hw
  obtain ⟨i,j,he,hij⟩ := hw
  have h := alt_coord x (Equiv.swap i j) w
  have hsw : w ∘ Equiv.swap i j = w := by
    funext t
    by_cases hi : t=i
    · subst t; simp [he]
    by_cases hj : t=j
    · subst t; simp [he]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [hsw,Perm.sign_swap hij] at h
  simp at h
  exact neg_eq_self.mp h.symm

theorem exists_order (w : DetWord n) (hw : Function.Injective w) :
    ∃ i : Fin (n+2), ∃ σ : Perm (Fin (n+1)), w = i.succAbove ∘ σ := by
  have hn : ¬Function.Surjective w := by
    intro h
    have := Fintype.card_le_of_surjective w h
    simp at this
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  choose f hf using fun t => Fin.exists_succAbove_eq (hi t)
  have hfi : Function.Injective f := fun a b h => hw (by rw [← hf,← hf b,h])
  exact ⟨i,Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).2 ⟨hfi,rfl⟩),
    funext fun t => (hf t).symm⟩

def restrict (K : Type) [Field K] [CharZero K] [Invertible (2:K)] (n : ℕ) :
    Alt K n →ₗ[K] DetSpace K n :=
  LinearMap.pi fun i => ((B K n).coord i.succAbove).comp (Alt K n).subtype

theorem restrict_injective : Function.Injective (restrict K n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  apply (B K n).repr.injective
  ext w
  change (B K n).coord w x.val = (B K n).coord w 0
  rw [map_zero]
  by_cases hw : Function.Injective w
  · obtain ⟨i,σ,rfl⟩ := exists_order w hw
    have h₀ : (B K n).coord i.succAbove x.val = 0 := congrFun hx i
    rw [alt_coord,h₀,mul_zero]
  · exact coord_zero hw

end DetDual
end
end Foulkes.MarkedBinary
