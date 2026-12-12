import Foulkes.MarkedBinary.WronskianFiberComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace Foulkes.MarkedBinary
open Module Matrix Finset
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] [CharZero K]

theorem wronskian_pivot_criterion (n : ℕ) (x : Fin (n+4) → K) (v : Fin (n+4)) (hv : x v ≠ 0)
    (C : (Fin (n+2) → K) →ₗ[K] (Fin (2*(n+3)-1) → K))
    (D : (Fin (2*(n+3)-1) → K) →ₗ[K] (Fin (n+2) → K))
    (hDC : ∀ z, D (C z) = z) (hDJ : ∀ u, D ((wronskianMatrix x).toLin' u) = 0)
    (E : Fin (n+4) ⊕ Fin (n+2) ≃ Fin (2*(n+3)-1+1))
    (M : Matrix (Fin (2*(n+3)-1+1)) (Fin (2*(n+3)-1+1)) K)
    (hM : ∀ (c : Fin (n+4) → K) (d : Fin (n+2) → K), M *ᵥ (Sum.elim c d ∘ E.symm) =
      Fin.cons (c v) (wronskianMatrix x *ᵥ c + ∑ i, d i • C (Pi.single i 1))) :
    M.det ≠ 0 := by
  intro h
  obtain ⟨w,hw,hw₀⟩ := (Matrix.exists_mulVec_eq_zero_iff (M:=M)).mpr h
  let c := fun i => w (E (.inl i))
  let d := fun i => w (E (.inr i))
  have he : Sum.elim c d ∘ E.symm = w := by
    funext j
    obtain ⟨i,rfl⟩ := E.surjective j
    cases i <;> simp [c,d]
  have hm := hM c d
  rw [he,hw₀] at hm
  have hc : c v = 0 := (congrFun hm 0).symm
  have htail : (wronskianMatrix x).toLin' c + ∑ i, d i • C (Pi.single i 1) = 0 :=
    funext fun i => (congrFun hm i.succ).symm
  have hd : d = 0 := by
    have h' := congrArg D htail
    simp only [map_add,hDJ,zero_add,map_sum,map_smul,hDC,map_zero] at h'
    have hd' := (Pi.basisFun K (Fin (n+2))).sum_repr d
    simpa [Pi.basisFun_apply] using hd'.symm.trans (by simpa [Pi.basisFun_apply] using h')
  have hJ : wronskianMatrix x *ᵥ c = 0 := by
    simpa only [hd,Pi.zero_apply,zero_smul,sum_const_zero,add_zero,toLin'_apply] using htail
  have hx : x ≠ 0 := fun h => hv (congrFun h v)
  obtain ⟨u,hu⟩ := (wronskianMatrix_mulVec_eq_zero_iff hx).mp hJ
  have hu₀ : u = 0 := (mul_eq_zero.mp (show u*x v = 0 from (congrFun hu v).symm.trans hc)).resolve_right hv
  apply hw
  rw [← he,hu,hu₀,zero_smul,hd]
  funext j
  simp only [Function.comp_apply]
  cases E.symm j <;> rfl

end
end Foulkes.MarkedBinary
