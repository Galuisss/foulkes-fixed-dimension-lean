import Foulkes.MarkedBinary.TensorDetMinor
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

namespace Foulkes.MarkedBinary
open Module Equiv Finset
open scoped BigOperators Classical
noncomputable section

namespace DetDual
variable {K : Type} [Field K] [CharZero K] [Invertible (2:K)] {n : ℕ}

def wedge (K : Type) [Field K] (w : DetWord n) : tensorPower K (DetSpace K n) (n+1) :=
  ∑ σ : Perm (Fin (n+1)), ((σ.sign:ℤ):K) • B K n (w ∘ σ)

theorem wedge_alt (w : DetWord n) : wedge K w ∈ Alt K n := by
  intro i
  unfold wedge
  rw [map_sum,← sum_neg_distrib]
  apply Fintype.sum_equiv (Equiv.mulRight (adjacentPerm i))
  intro σ
  rw [map_smul]
  have he := tensorAdjacentSwap_wordBasis (LinearMap.id : Module.End K (DetSpace K n))
    (std K n) (fun _ => 0) (by intro; simp) n i (w ∘ σ)
  rw [B,he]
  change _ = -((((σ * adjacentPerm i).sign:ℤ):K) • _)
  simp only [map_mul,sign_adjacent,mul_neg,mul_one,Fin.val_zero,mul_zero,pow_zero,one_smul]
  simp [Function.comp_assoc]
  symm
  exact (congrArg Neg.neg (neg_smul ((σ.sign:ℤ):K)
    (B K n (w ∘ σ ∘ adjacentPerm i)))).trans (neg_neg _)

omit [CharZero K] [Invertible (2:K)] in
theorem wedge_pairing (w : DetWord n) (x : DetSpace K n) :
    detPairing K n (wedge K w) x =
      (Fintype.card (Perm (Fin (n+1))):K) * detPairing K n (B K n w) x := by
  rw [wedge,map_sum,LinearMap.sum_apply]
  have ht (σ : Perm (Fin (n+1))) :
      detPairing K n (((σ.sign:ℤ):K) • B K n (w ∘ σ)) x = detPairing K n (B K n w) x := by
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,pairing_perm]
    rcases Int.units_eq_one_or σ.sign with h|h <;> simp [h]
  simp_rw [ht,sum_const,card_univ,nsmul_eq_mul]

theorem surj : Function.Surjective ((detPairing K n).comp (Alt K n).subtype) := by
  let L := (detPairing K n).comp (Alt K n).subtype
  let e (i : Fin (n+2)) : Alt K n := ⟨wedge K i.succAbove,wedge_alt _⟩
  have hoff (i j : Fin (n+2)) (h : j ≠ i) : L (e i) (std K n j) = 0 := by
    change detPairing K n (wedge K i.succAbove) (std K n j) = 0
    rw [wedge_pairing,pairing_off _ _ h,mul_zero]
  have hnonzero (i : Fin (n+2)) : L (e i) (std K n i) ≠ 0 := by
    change detPairing K n (wedge K i.succAbove) (std K n i) ≠ 0
    rw [wedge_pairing]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') (pairing_diag _ _)
  intro f
  let c (i : Fin (n+2)) := f (std K n i) / L (e i) (std K n i)
  refine ⟨∑ i, c i • e i,?_⟩
  change L _ = _
  apply (std K n).ext
  intro j
  rw [map_sum,LinearMap.sum_apply,sum_eq_single j]
  · rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
    exact div_mul_cancel₀ _ (hnonzero j)
  · intro i _ hi
    rw [map_smul,LinearMap.smul_apply,hoff _ _ (Ne.symm hi),smul_zero]
  · simp

end DetDual
open DetDual

/-- In dimension n+2, pairing n+1 alternating slots with the last column
of the determinant identifies them with the full dual space. -/
theorem detPairing_alternating_bijective (K : Type) [Field K] [CharZero K] [Invertible (2:K)]
    (n : ℕ) : Function.Bijective ((detPairing K n).comp (Alt K n).subtype) := by
  let : FiniteDimensional K (Alt K n) := FiniteDimensional.of_injective
    (DetDual.restrict K n) restrict_injective
  have hs := surj (K:=K) (n:=n)
  have he : finrank K (Alt K n) = finrank K (DetSpace K n →ₗ[K] K) := by
    apply le_antisymm
    · rw [Module.finrank_linearMap_self]
      exact LinearMap.finrank_le_finrank_of_injective (restrict_injective (K:=K) (n:=n))
    · exact LinearMap.finrank_le_finrank_of_surjective hs
  let L : Alt K n →ₗ[K] (DetSpace K n →ₗ[K] K) := (detPairing K n).comp (Alt K n).subtype
  have hh := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (K:=K) (V:=↥(Alt K n)) (V₂:=DetSpace K n →ₗ[K] K) (f:=L) he
  exact ⟨hh.mpr hs,hs⟩

end
end Foulkes.MarkedBinary
