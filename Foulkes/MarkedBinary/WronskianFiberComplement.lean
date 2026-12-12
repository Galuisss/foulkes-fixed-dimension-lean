import Foulkes.MarkedBinary.ThreeTermHomotopy

namespace Foulkes.MarkedBinary
open Module Matrix
noncomputable section
variable {K : Type} [Field K] [CharZero K]

/-- The projection complementary to the image of the Wronskian, factored
through the coordinates used in determinant duality. -/
theorem wronskian_fiber_complement (n : ℕ) (x : Fin (n+3+1) → K) (hx : x ≠ 0) :
    ∃ L : (Fin (n+3+1) → K) →ₗ[K] K,
    ∃ H : (Fin (2*(n+3)-1) → K) →ₗ[K] (Fin (n+3+1) → K),
    ∃ C : (Fin (n+2) → K) →ₗ[K] (Fin (2*(n+3)-1) → K),
    ∃ D : (Fin (2*(n+3)-1) → K) →ₗ[K] (Fin (n+2) → K),
      (∀ c, L (coefficientLine x c) = c) ∧
      (∀ u, H ((wronskianMatrix x).toLin' u) + coefficientLine x (L u) = u) ∧
      (∀ w, C (D w) = w - (wronskianMatrix x).toLin' (H w)) ∧
      (∀ z, D (C z) = z) ∧ (∀ u, D ((wronskianMatrix x).toLin' u) = 0) := by
  obtain ⟨L,H,hL,hH⟩ := wronskian_threeTerm_split x hx
  let J := (wronskianMatrix x).toLin'
  let P := J.comp H
  let Q := LinearMap.ker P
  have hker : LinearMap.ker J = LinearMap.range (coefficientLine x) := by
    ext u
    change (wronskianMatrix x *ᵥ u = 0) ↔ ∃ c : K, c • x = u
    rw [wronskianMatrix_mulVec_eq_zero_iff hx]
    exact exists_congr fun _ => eq_comm
  have hPJ (u) : P (J u) = J u := by
    have ha : J (coefficientLine x (L u)) = 0 :=
      LinearMap.mem_ker.mp (by rw [hker]; exact ⟨_,rfl⟩)
    have he := congrArg J (hH u)
    rw [map_add,ha,add_zero] at he
    exact he
  have hr : LinearMap.range P = LinearMap.range J := by
    apply le_antisymm
    · exact LinearMap.range_comp_le_range _ _
    · rintro _ ⟨u,rfl⟩
      exact ⟨_,hPJ u⟩
  have hq : finrank K Q = finrank K (Fin (n+2) → K) := by
    have h₁ := J.finrank_range_add_finrank_ker
    have h₂ := P.finrank_range_add_finrank_ker
    have hA : Function.Injective (coefficientLine x) := Function.LeftInverse.injective
      (show Function.LeftInverse L (coefficientLine x) from hL)
    rw [hker,LinearMap.finrank_range_of_inj hA] at h₁
    rw [hr] at h₂
    simp only [finrank_self,finrank_pi,Fintype.card_fin] at h₁ h₂ ⊢
    unfold Q
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hq
  let proj := (LinearMap.id-P).codRestrict Q (by
    intro w
    change P (w-P w) = 0
    rw [map_sub,show P (P w) = P w from hPJ (H w),sub_self])
  refine ⟨L,H,Q.subtype.comp e.symm.toLinearMap,e.toLinearMap.comp proj,hL,hH,?_,?_,?_⟩
  · intro w
    change (e.symm (e (proj w))).val = _
    rw [e.symm_apply_apply]
    rfl
  · intro z
    change e (proj (e.symm z).val) = z
    rw [show proj (e.symm z).val = e.symm z from Subtype.ext (show
      (e.symm z).val-P (e.symm z).val = (e.symm z).val by
        rw [LinearMap.mem_ker.mp (e.symm z).property,sub_zero]), e.apply_symm_apply]
  · intro u
    change e (proj (J u)) = 0
    rw [show proj (J u) = 0 from Subtype.ext (show J u - P (J u) = 0 by rw [hPJ,sub_self]),map_zero]

end
end Foulkes.MarkedBinary
