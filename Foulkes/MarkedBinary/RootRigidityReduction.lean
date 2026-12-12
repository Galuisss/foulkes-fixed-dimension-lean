import Foulkes.MarkedBinary.RootPairPolynomials
import Foulkes.MarkedBinary.DeletedFactorSpan

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

private def jointMarkerLinearOver {R : Type*} [CommRing R] [Algebra ℂ R]
    (F : Equation 2) (A : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R →ₗ[R] R where
  toFun := jointMarkerFormOver F A
  map_add' P Q := by
    simp only [jointMarkerFormOver,map_add,mul_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
      add_mul,Finset.sum_add_distrib]
  map_smul' r P := by
    simp only [jointMarkerFormOver,map_smul,mul_smul_comm,coeff_smul,RingHom.id_apply,
      smul_mul_assoc,Finset.smul_sum]

private theorem map_rootProduct {b : ℕ} {R : Type*} [CommRing R]
    (f : RootPolynomial b →+* R) (S : Finset (Fin b)) :
    MvPolynomial.map f (rootProduct S) = ∏ j ∈ S, (X 0 + C (f (X j)) * X 1) := by
  simp only [rootProduct,rootLinear,map_prod,map_add,map_mul,map_X,map_C]

private theorem affine_joint_zero_of_rootPairs {b : ℕ} (hb : 2 < b) (F : Equation 2)
    (hroot : ∀ i j : Fin b, rootPair F i j=0) (D : Binary) (hD : D.IsHomogeneous (b-2))
    (x : Fin b → ℂ) : jointMarkerForm F (∏ i, binaryLinear ![1,x i]) D = 0 := by
  let R := RootPolynomial b
  let K := FractionRing R
  let f : R →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ R K
  have hf : Function.Injective f := IsFractionRing.injective R K
  let A : MvPolynomial (Fin 2) K := MvPolynomial.map f.toRingHom (rootProduct univ)
  let D' : MvPolynomial (Fin 2) R := MvPolynomial.map C D
  let D'' : MvPolynomial (Fin 2) K := MvPolynomial.map f.toRingHom D'
  let G := jointMarkerLinearOver F A
  let i : Fin b := ⟨0,by omega⟩
  let S := (univ : Finset (Fin b)).erase i
  let y (j : Fin b) : K := -f (X j)
  have hy : Function.Injective y := fun u v h => X_injective (hf (neg_injective h))
  have hS : S.Nonempty := ⟨⟨1,by omega⟩,by simp [S,i]⟩
  have hs : S.card=b-1 := by simp [S]
  have hspan := deleted_binary_factor_span_finset S hS y hy.injOn D''
    (by rw [hs,Nat.sub_sub]; exact (hD.map C).map f.toRingHom)
  have hAnn : Submodule.span K (Set.range fun j : S =>
      (∏ k ∈ S.erase j.1, (X 0-C (y k)*X 1) : MvPolynomial (Fin 2) K)) ≤ LinearMap.ker G := by
    apply Submodule.span_le.2
    rintro _ ⟨⟨j,hj⟩,rfl⟩
    have hij : j ≠ i := (mem_erase.mp hj).1
    have hp : rootJoint F i j = 0 := by
      have h := hroot i j
      unfold rootPair at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (fun h => hij (X_injective h)))
    have he := congrArg f hp
    rw [map_zero] at he
    unfold rootJoint at he
    rw [map_jointMarkerFormOver] at he
    have hv : (∏ k ∈ S.erase j, (X 0 - C (y k)*X 1) : MvPolynomial (Fin 2) K) =
        ∏ k ∈ ((univ.erase i).erase j), (X 0 + C (f (X k))*X 1) := by
      apply Finset.prod_congr rfl
      intro k _
      change (X 0 - C (-f (X k)) * X 1 : MvPolynomial (Fin 2) K) = _
      rw [map_neg]
      ring
    apply LinearMap.mem_ker.mpr
    change jointMarkerFormOver F A (∏ k ∈ S.erase j, (X 0 - C (y k)*X 1)) = 0
    rw [hv]
    rw [map_rootProduct f.toRingHom ((univ.erase i).erase j)] at he
    exact he
  have hz : jointMarkerFormOver F (rootProduct univ) D' = 0 := by
    apply hf
    rw [map_zero,map_jointMarkerFormOver]
    exact LinearMap.mem_ker.mp (hAnn hspan)
  have he := congrArg (aeval x : R →ₐ[ℂ] ℂ) hz
  rw [map_zero,map_jointMarkerFormOver,eval_rootProduct,jointMarkerFormOver_complex] at he
  have heD : MvPolynomial.map (aeval x : R →ₐ[ℂ] ℂ).toRingHom D' = D := by
    dsimp only [D']
    rw [MvPolynomial.map_map]
    have hr : (aeval x : R →ₐ[ℂ] ℂ).toRingHom.comp C = RingHom.id ℂ := by ext r; simp
    rw [hr,MvPolynomial.map_id]
  rwa [heD] at he

private theorem eval_scale_homogeneous {σ : Type*} (F : MvPolynomial σ ℂ) {n : ℕ}
    (hom : F.IsHomogeneous n) (v : σ → ℂ) (s : ℂ) :
    eval (fun i => s*v i) F = s^n * eval v F := by
  have h := weighted_evaluation_pencil (fun _ => (1:ℕ)) F hom v
  have hs := congrArg (Polynomial.evalRingHom s) h
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,pow_one] at hs
  let v' (i : σ) := Polynomial.C (v i) * Polynomial.X
  have he : (Polynomial.evalRingHom s).comp (aeval v').toRingHom = eval (fun i => s*v i) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X,eval_X,
        v',Polynomial.coe_evalRingHom,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      exact mul_comm _ _
  have he' := DFunLike.congr_fun he F
  rw [RingHom.comp_apply] at he'
  change Polynomial.eval s (aeval v' F) = eval (fun i => s*v i) F at he'
  exact he'.symm.trans (hs.trans (mul_comm _ _))

theorem jointMarkerForm_smul_first {a : ℕ} (F : Equation 2) (hom : F.IsHomogeneous a)
    (A D : Binary) (s : ℂ) :
    jointMarkerForm F (s • A) D = s^(a-1) * jointMarkerForm F A D := by
  unfold jointMarkerForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  change _ * eval (fun r => (rename (Sum.inl : Fin 2 → FormLetter 2) (s • A)).coeff r) (pderiv d F) =
    s^(a-1) * (_ * eval (fun r => (rename (Sum.inl : Fin 2 → FormLetter 2) A).coeff r) (pderiv d F))
  have he (r : FormIndex 2) :
      (rename (Sum.inl : Fin 2 → FormLetter 2) (s • A)).coeff r =
        s * (rename (Sum.inl : Fin 2 → FormLetter 2) A).coeff r := by simp
  -- The internal binary inclusion is the ordinary variable renaming.
  simp only [show (fun r : FormIndex 2 => (rename (Sum.inl : Fin 2 → FormLetter 2) (s • A)).coeff r) =
    (fun r => s * (rename (Sum.inl : Fin 2 → FormLetter 2) A).coeff r) from funext he]
  rw [eval_scale_homogeneous _ (hom.pderiv (i:=d)),mul_left_comm]

private theorem normalize_binary_product {b : ℕ} (v : Fin b → Fin 2 → ℂ)
    (hv : ∀ i, v i 0 ≠ 0) :
    (∏ i, binaryLinear (v i)) =
      (∏ i, v i 0) • (∏ i, binaryLinear ![1,v i 1/v i 0]) := by
  have he (i : Fin b) : binaryLinear (v i) = C (v i 0) * binaryLinear ![1,v i 1/v i 0] := by
    have hh : v i 0 * (v i 1/v i 0) = v i 1 := mul_div_cancel₀ _ (hv i)
    simp only [binaryLinear,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_fin_one,map_one,one_mul,mul_add,← mul_assoc,← map_mul,hh]
  simp only [he,C_mul']
  exact Finset.prod_smul _ _ _

private theorem joint_zero_of_affine {b a : ℕ} (F : Equation 2) (hom : F.IsHomogeneous a)
    (D : Binary)
    (affine : ∀ x : Fin b → ℂ, jointMarkerForm F (∏ j, binaryLinear ![1,x j]) D = 0)
    (v : Fin b → Fin 2 → ℂ) : jointMarkerForm F (∏ j, binaryLinear (v j)) D = 0 := by
  let R := MvPolynomial (Fin b × Fin 2) ℂ
  let Q : MvPolynomial (Fin 2) R := ∏ i : Fin b, ∑ j : Fin 2, C (X (i,j)) * X j
  let J := jointMarkerFormOver F Q (MvPolynomial.map C D)
  let L : R := ∏ i : Fin b, X (i,0)
  have hL : L≠0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => X_ne_zero _)
  have hpoint (x : Fin b × Fin 2 → ℂ) :
      eval x J = jointMarkerForm F (∏ j : Fin b, binaryLinear (fun k => x (j,k))) D := by
    change (aeval x : R →ₐ[ℂ] ℂ) (jointMarkerFormOver F Q (MvPolynomial.map C D)) = _
    rw [map_jointMarkerFormOver, jointMarkerFormOver_complex]
    have hQ : MvPolynomial.map (aeval x : R →ₐ[ℂ] ℂ).toRingHom Q =
        ∏ j : Fin b, binaryLinear (fun k => x (j,k)) := by
      simp only [Q,binaryLinear,map_prod,map_sum,map_mul,map_C,map_X,AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe,aeval_X]
    have hD : MvPolynomial.map (aeval x : R →ₐ[ℂ] ℂ).toRingHom (MvPolynomial.map C D) = D := by
      rw [MvPolynomial.map_map]
      have he : (aeval x : R →ₐ[ℂ] ℂ).toRingHom.comp C = RingHom.id ℂ := by ext c; simp
      rw [he,MvPolynomial.map_id]
    rw [hQ,hD]
  have hzero : L*J=0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul,map_zero,hpoint]
    by_cases hx : eval x L=0
    · simp [hx]
    · have hv := Finset.prod_ne_zero_iff.mp (show (∏ i : Fin b, x (i,0)) ≠ 0 by
        simpa [L] using hx)
      rw [normalize_binary_product _ (fun i => hv i (mem_univ i)), jointMarkerForm_smul_first F hom,
        affine,mul_zero,mul_zero]
  have hz := (mul_eq_zero.mp hzero).resolve_left hL
  have he := hpoint (fun p => v p.1 p.2)
  rw [hz,map_zero] at he
  exact he.symm

/-- The abstract cubic-difference assertion suffices for the actual two-marker
Wronskian injection used in the binary equation reduction. -/
theorem jointMarkerWronskianInjective_of_cubic_rigidity
    (rigid : CubicRootDifferenceRigidity) : JointMarkerWronskianInjective := by
  intro a b hab F hom _ _ repeated A D hA hD
  by_cases ha : a=0
  · subst a
    rw [← totalDegree_zero_iff_isHomogeneous,totalDegree_eq_zero_iff_eq_C] at hom
    rw [hom]
    simp [jointMarkerForm]
  have hb : 2 < b := by omega
  have hroot := rootPair_zero_of_cubic_rigidity rigid hab (by omega) F hom repeated
  obtain ⟨v,hv⟩ := exists_binary_split (by omega : 0 < b) A hA
  rw [hv]
  apply joint_zero_of_affine F hom D _ v
  exact affine_joint_zero_of_rootPairs hb F hroot D hD

end
end Foulkes.MarkedBinary
