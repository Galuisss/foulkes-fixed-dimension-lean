import Foulkes.MarkedBinary.WronskianAugmentation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Finset.Piecewise

namespace Foulkes.MarkedBinary

open Module Matrix MvPolynomial Finset
open scoped Classical BigOperators
noncomputable section

variable {K : Type} [Field K] {b w p : ℕ}

abbrev FiberW (K : Type) (w : ℕ) := Fin w → K

def combineCoordinates (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (c : Fin (b+1) → K) (d : Fin (p+1) → K) : Fin (w+1) → K :=
  Sum.elim c d ∘ E.symm

theorem rawPointAugmentation_mulVec (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (J : Matrix (Fin w) (Fin (b+1)) K) (v : Fin (b+1)) (u : Fin (p+1) → FiberW K w)
    (c : Fin (b+1) → K) (d : Fin (p+1) → K) :
    rawPointAugmentation E J v u *ᵥ combineCoordinates E c d =
      Fin.cons (c v) (J *ᵥ c + ∑ i, d i • u i) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · change Pi.single (E (.inl v)) (1:K) ⬝ᵥ combineCoordinates E c d = c v
    rw [single_dotProduct,one_mul]
    simp [combineCoordinates]
  · change (∑ j, (E.symm j).elim (J k) (fun t => u t k) * combineCoordinates E c d j) = _
    rw [← Equiv.sum_comp E]
    simp [combineCoordinates,mulVec,dotProduct,smul_eq_mul,mul_comm,Finset.sum_apply]

/-- The pivot determinant vanishes when one tail column belongs to the
Wronskian image. -/
theorem rawPointAugmentation_det_eq_zero (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (J : Matrix (Fin w) (Fin (b+1)) K) (x : Fin (b+1) → K) (hJ : J *ᵥ x=0)
    (v : Fin (b+1)) (hv : x v ≠ 0) (u : Fin (p+1) → FiberW K w)
    (i : Fin (p+1)) (y : Fin (b+1) → K) (hi : u i = J *ᵥ y) :
    (rawPointAugmentation E J v u).det = 0 := by
  let c := y-(y v / x v) • x
  let d : Fin (p+1) → K := Pi.single i (-1)
  have hc : c v = 0 := by
    simp [c,smul_eq_mul,div_mul_cancel₀ _ hv]
  have hJc : J *ᵥ c = J *ᵥ y := by
    simp [c,Matrix.mulVec_sub,Matrix.mulVec_smul,hJ]
  have hd : (∑ j, d j • u j) = -u i := by
    simp [d,Pi.single_apply,ite_smul]
  have hz : rawPointAugmentation E J v u *ᵥ combineCoordinates E c d = 0 := by
    rw [rawPointAugmentation_mulVec,hc,hJc,hd,hi,add_neg_cancel]
    funext k
    refine Fin.cases ?_ (fun j => ?_) k <;> rfl
  have hn : combineCoordinates E c d ≠ 0 := by
    intro he
    have h := congrFun he (E (.inr i))
    simp [combineCoordinates,d] at h
  by_contra h
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ h)
  exact hn ((Matrix.mulVec_injective_of_isUnit hu) (by simpa only [Matrix.mulVec_zero] using hz))

def pointAugmentation {b : ℕ} [Nontrivial (Fin (b+1))]
    (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (J : Matrix (Fin w) (Fin (b+1)) (CoefficientRing K b)) (hJ : J *ᵥ MvPolynomial.X=0)
    (x : Fin (b+1) → K) :
    FiberW K w [⋀^Fin (p+1)]→ₗ[K] K :=
  (aeval x).toLinearMap.compAlternatingMap (normalizedAugmentationAlternating E J hJ)

theorem pointAugmentation_aeval_mul {b : ℕ} [Nontrivial (Fin (b+1))]
    (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (J : Matrix (Fin w) (Fin (b+1)) (CoefficientRing K b)) (hJ : J *ᵥ MvPolynomial.X=0)
    (x : Fin (b+1) → K) (v : Fin (b+1)) (u : Fin (p+1) → FiberW K w) :
    x v * pointAugmentation E J hJ x u = (rawPointAugmentation E (J.map (aeval x)) v u).det :=
  normalizedAugmentation_aeval_mul E J hJ u v x

theorem pointAugmentation_zero_of_column_image {b : ℕ} [Nontrivial (Fin (b+1))]
    (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (J : Matrix (Fin w) (Fin (b+1)) (CoefficientRing K b)) (hJ : J *ᵥ MvPolynomial.X=0)
    (x : Fin (b+1) → K) (v : Fin (b+1)) (hv : x v ≠ 0)
    (u : Fin (p+1) → FiberW K w) (i : Fin (p+1)) (y : Fin (b+1) → K)
    (hi : u i = J.map (aeval x) *ᵥ y) : pointAugmentation E J hJ x u = 0 := by
  have he (j : Fin w) := congrFun hJ j
  have hj : J.map (aeval x) *ᵥ x = 0 := by
    funext j
    simpa [mulVec,dotProduct] using congrArg (aeval x) (he j)
  have hz := (pointAugmentation_aeval_mul E J hJ x v u).trans
    (rawPointAugmentation_det_eq_zero E (J.map (aeval x)) x hj v hv u i y hi)
  exact (mul_eq_zero.mp hz).resolve_left hv

/-- The determinant augmentation factors through the Wronskian quotient.
On the quotient it is the ordinary determinant times a nonzero scalar. -/
theorem pointAugmentation_factor {b : ℕ} [Nontrivial (Fin (b+1))]
    (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (J : Matrix (Fin w) (Fin (b+1)) (CoefficientRing K b)) (hJ : J *ᵥ MvPolynomial.X=0)
    (x : Fin (b+1) → K) (v : Fin (b+1)) (hv : x v ≠ 0)
    (C₀ : (Fin (p+1) → K) →ₗ[K] FiberW K w) (D : FiberW K w →ₗ[K] Fin (p+1) → K)
    (H : FiberW K w →ₗ[K] Fin (b+1) → K)
    (hC : ∀ z, z = C₀ (D z) + J.map (aeval x) *ᵥ H z)
    (hdet : (rawPointAugmentation E (J.map (aeval x)) v
      (fun i => C₀ (Pi.single i 1))).det ≠ 0) :
    ∃ scale : K, scale ≠ 0 ∧ ∀ u : Fin (p+1) → FiberW K w,
      pointAugmentation E J hJ x u = scale * Matrix.detRowAlternating (D ∘ u) := by
  let F := pointAugmentation E J hJ x
  let f := F.toMultilinearMap
  let G := F.compLinearMap C₀
  let bQ := Pi.basisFun K (Fin (p+1))
  let scale := G bQ
  have hG : G = scale • Matrix.detRowAlternating := by
    rw [AlternatingMap.eq_smul_basis_det (e:=bQ) G,Pi.basisFun_det]
  have hscale : scale ≠ 0 := by
    intro h
    have he := pointAugmentation_aeval_mul E J hJ x v (fun i => C₀ (Pi.single i 1))
    apply hdet
    rw [← he]
    have h' : pointAugmentation E J hJ x (fun i => C₀ (Pi.single i 1)) = 0 := by
      simpa [scale,G,bQ,F] using h
    rw [h',mul_zero]
  refine ⟨scale,hscale,?_⟩
  intro u
  have he : ∀ S : Finset (Fin (p+1)), f (S.piecewise (C₀ ∘ D ∘ u) u) = f u := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      let w := S.piecewise (C₀ ∘ D ∘ u) u
      have hw : w a = u a := by simp [w,ha]
      have hpoint : f (Function.update w a (C₀ (D (u a)))) = f w := by
        have he := f.map_update_add w a (C₀ (D (u a))) (J.map (aeval x) *ᵥ H (u a))
        rw [← hC,← hw,Function.update_eq_self] at he
        have hzero : f (Function.update w a (J.map (aeval x) *ᵥ H (w a))) = 0 :=
          pointAugmentation_zero_of_column_image E J hJ x v hv _ a (H (w a)) (by simp)
        rw [hzero,add_zero,hw] at he
        exact he.symm
      rw [Finset.piecewise_insert]
      exact hpoint.trans ih
  have hu : F (C₀ ∘ D ∘ u) = F u := by simpa [f] using he Finset.univ
  rw [← hu]
  change G (D ∘ u) = _
  rw [hG]
  rfl

end
end Foulkes.MarkedBinary
