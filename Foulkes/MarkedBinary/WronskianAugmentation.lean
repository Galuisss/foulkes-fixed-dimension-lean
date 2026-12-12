import Foulkes.MarkedBinary.WronskianMatrix
import Foulkes.MarkedBinary.DeterminantPivot
import Foulkes.MarkedBinary.TensorMultilinear

namespace Foulkes.MarkedBinary

open Matrix MvPolynomial Module
open scoped Classical BigOperators
noncomputable section

variable {K : Type} [Field K] {b w p : ℕ}

abbrev CoefficientRing (K : Type) [Field K] (b : ℕ) := MvPolynomial (Fin (b+1)) K

def augmentedColumns (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (J : Matrix (Fin w) (Fin (b+1)) (CoefficientRing K b))
    (u : Fin (p+1) → Fin w → K) : Matrix (Fin w) (Fin (w+1)) (CoefficientRing K b) :=
  Matrix.of fun i j => (E.symm j).elim (J i) (fun t => MvPolynomial.C (u t i))

private def augmentedKernel (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1)) :
    Fin (w+1) → CoefficientRing K b :=
  fun i => (E.symm i).elim MvPolynomial.X (fun _ => 0)

private theorem augmentedColumns_mulVec (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (J : Matrix (Fin w) (Fin (b+1)) (CoefficientRing K b))
    (hJ : J *ᵥ MvPolynomial.X = 0) (u : Fin (p+1) → Fin w → K) :
    augmentedColumns E J u *ᵥ augmentedKernel E = 0 := by
  funext i
  unfold mulVec dotProduct
  rw [← Equiv.sum_comp E]
  simp only [augmentedColumns,augmentedKernel,Matrix.of_apply,Equiv.symm_apply_apply,
    Fintype.sum_sum_type, Sum.elim_inl,Sum.elim_inr,mul_zero,Finset.sum_const_zero,add_zero]
  exact congrFun hJ i

def rawAugmentation (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (J : Matrix (Fin w) (Fin (b+1)) (CoefficientRing K b))
    (v : Fin (b+1)) (u : Fin (p+1) → Fin w → K) :
    Matrix (Fin (w+1)) (Fin (w+1)) (CoefficientRing K b) :=
  pivotMatrix (augmentedColumns E J u) (E (.inl v))

private theorem rawAugmentation_update [DecidableEq (Fin (p+1))] (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (J : Matrix (Fin w) (Fin (b+1)) (CoefficientRing K b)) (v : Fin (b+1))
    (u : Fin (p+1) → Fin w → K) (i : Fin (p+1)) (z : Fin w → K) :
    rawAugmentation E J v (Function.update u i z) =
      (rawAugmentation E J v u).updateCol (E (.inr i)) (Fin.cons 0 (MvPolynomial.C ∘ z)) := by
  apply Matrix.ext
  intro r t
  obtain ⟨c,rfl⟩ := E.surjective t
  refine Fin.cases ?_ (fun s => ?_) r
  · change Pi.single (M:=fun _ => CoefficientRing K b) (E (.inl v)) 1 (E c) =
      ((rawAugmentation E J v u).updateCol (E (.inr i)) (Fin.cons 0 (MvPolynomial.C ∘ z))) 0 (E c)
    by_cases h : c = .inr i
    · subst c
      rw [Matrix.updateCol_self]
      simp
    · rw [Matrix.updateCol_ne (fun hc => h (E.injective hc))]
      rfl
  · cases c with
    | inl j =>
      rw [Matrix.updateCol_ne (fun h => by have h' := E.injective h; cases h')]
      change (E.symm (E (.inl j))).elim (J s) (fun t => MvPolynomial.C (Function.update u i z t s)) =
        (E.symm (E (.inl j))).elim (J s) (fun t => MvPolynomial.C (u t s))
      rw [Equiv.symm_apply_apply]
      rfl
    | inr j =>
      by_cases h : j=i
      · subst j
        rw [Matrix.updateCol_self]
        change (E.symm (E (.inr i))).elim (J s) (fun t => MvPolynomial.C (Function.update u i z t s)) =
          MvPolynomial.C (z s)
        simp
      · rw [Matrix.updateCol_ne (fun hc => h (Sum.inr.inj (E.injective hc)))]
        change (E.symm (E (.inr j))).elim (J s) (fun t => MvPolynomial.C (Function.update u i z t s)) =
          (E.symm (E (.inr j))).elim (J s) (fun t => MvPolynomial.C (u t s))
        simp [h]

private theorem rawAugmentation_det_add [DecidableEq (Fin (p+1))] (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (J : Matrix (Fin w) (Fin (b+1)) (CoefficientRing K b)) (v : Fin (b+1))
    (u : Fin (p+1) → Fin w → K) (i : Fin (p+1)) (z z' : Fin w → K) :
    (rawAugmentation E J v (Function.update u i (z+z'))).det =
      (rawAugmentation E J v (Function.update u i z)).det +
        (rawAugmentation E J v (Function.update u i z')).det := by
  simp only [rawAugmentation_update]
  let liftColumn (u : Fin w → K) : Fin (w+1) → CoefficientRing K b := Fin.cons 0 (MvPolynomial.C ∘ u)
  have hlift : liftColumn (z+z') = liftColumn z + liftColumn z' := by
    funext t
    refine Fin.cases ?_ (fun s => ?_) t
    · change (0:CoefficientRing K b)=0+0
      exact (add_zero _).symm
    · change MvPolynomial.C (z s+z' s) = MvPolynomial.C (z s)+MvPolynomial.C (z' s)
      exact map_add _ _ _
  change ((rawAugmentation E J v u).updateCol (E (.inr i)) (liftColumn (z+z'))).det =
    ((rawAugmentation E J v u).updateCol (E (.inr i)) (liftColumn z)).det +
      ((rawAugmentation E J v u).updateCol (E (.inr i)) (liftColumn z')).det
  rw [hlift,Matrix.det_updateCol_add]

private theorem rawAugmentation_det_smul [DecidableEq (Fin (p+1))] (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (J : Matrix (Fin w) (Fin (b+1)) (CoefficientRing K b)) (v : Fin (b+1))
    (u : Fin (p+1) → Fin w → K) (i : Fin (p+1)) (c : K) (z : Fin w → K) :
    (rawAugmentation E J v (Function.update u i (c • z))).det =
      c • (rawAugmentation E J v (Function.update u i z)).det := by
  simp only [rawAugmentation_update]
  rw [show Fin.cons (0 : CoefficientRing K b) (MvPolynomial.C ∘ (c • z)) =
      (MvPolynomial.C c) • Fin.cons 0 (MvPolynomial.C ∘ z) by
        funext t; refine Fin.cases ?_ (fun s => ?_) t <;> simp [smul_eq_mul],
    Matrix.det_updateCol_smul]
  rw [Algebra.smul_def]
  rfl

/-- Augmenting the Wronskian columns by tail vectors defines a multilinear
polynomial determinant after division by the coefficient used as pivot. -/
def normalizedAugmentation {b : ℕ} [Nontrivial (Fin (b+1))]
    (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (J : Matrix (Fin w) (Fin (b+1)) (CoefficientRing K b))
    (hJ : J *ᵥ MvPolynomial.X = 0) :
    MultilinearMap K (fun _ : Fin (p+1) => Fin w → K) (CoefficientRing K b) := by
  let q (u : Fin (p+1) → Fin w → K) := Classical.choose
    (exists_normalized_pivot (augmentedColumns E J u) (augmentedKernel E)
      (fun j => E (.inl j)) (fun j => by simp [augmentedKernel])
      (augmentedColumns_mulVec E J hJ u) 0)
  have hq (u : Fin (p+1) → Fin w → K) (v : Fin (b+1)) :
      (rawAugmentation E J v u).det = MvPolynomial.X v * q u :=
    Classical.choose_spec (exists_normalized_pivot (augmentedColumns E J u) (augmentedKernel E)
      (fun j => E (.inl j)) (fun j => by simp [augmentedKernel])
      (augmentedColumns_mulVec E J hJ u) 0) v
  refine ⟨q,?_,?_⟩
  · intro _ u i z z'
    apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (R:=K) (0 : Fin (b+1)))
    rw [mul_add,← hq,← hq,← hq,rawAugmentation_det_add]
  · intro _ u i c z
    apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (R:=K) (0 : Fin (b+1)))
    rw [← hq,mul_smul_comm,← hq,rawAugmentation_det_smul]

theorem normalizedAugmentation_mul {b : ℕ} [Nontrivial (Fin (b+1))]
    (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (J : Matrix (Fin w) (Fin (b+1)) (CoefficientRing K b))
    (hJ : J *ᵥ MvPolynomial.X = 0) (u : Fin (p+1) → Fin w → K) (v : Fin (b+1)) :
    MvPolynomial.X v * normalizedAugmentation E J hJ u = (rawAugmentation E J v u).det :=
  (Classical.choose_spec (exists_normalized_pivot (augmentedColumns E J u) (augmentedKernel E)
    (fun j => E (.inl j)) (fun j => by simp [augmentedKernel])
    (augmentedColumns_mulVec E J hJ u) 0) v).symm


def rawPointAugmentation (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (J : Matrix (Fin w) (Fin (b+1)) K) (v : Fin (b+1)) (u : Fin (p+1) → Fin w → K) :
    Matrix (Fin (w+1)) (Fin (w+1)) K :=
  pivotMatrix (Matrix.of fun i j => (E.symm j).elim (J i) (fun t => u t i)) (E (.inl v))

theorem rawAugmentation_aeval (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (J : Matrix (Fin w) (Fin (b+1)) (CoefficientRing K b)) (v : Fin (b+1))
    (u : Fin (p+1) → Fin w → K) (x : Fin (b+1) → K) :
    (rawAugmentation E J v u).map (aeval x) = rawPointAugmentation E (J.map (aeval x)) v u := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun k => ?_) i
  · change aeval x (Pi.single (M:=fun _ => CoefficientRing K b) (E (.inl v)) 1 j) =
      Pi.single (M:=fun _ => K) (E (.inl v)) 1 j
    by_cases h : j = E (.inl v) <;> simp [h]
  · obtain ⟨t,rfl⟩ := E.surjective j
    change aeval x ((E.symm (E t)).elim (J k) (fun y => MvPolynomial.C (u y k))) =
      (E.symm (E t)).elim ((J.map (aeval x)) k) (fun y => u y k)
    rw [Equiv.symm_apply_apply]
    cases t <;> simp

theorem normalizedAugmentation_aeval_mul {b : ℕ} [Nontrivial (Fin (b+1))]
    (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (J : Matrix (Fin w) (Fin (b+1)) (CoefficientRing K b)) (hJ : J *ᵥ MvPolynomial.X = 0)
    (u : Fin (p+1) → Fin w → K) (v : Fin (b+1)) (x : Fin (b+1) → K) :
    x v * aeval x (normalizedAugmentation E J hJ u) =
      (rawPointAugmentation E (J.map (aeval x)) v u).det := by
  have he := congrArg (aeval x) (normalizedAugmentation_mul E J hJ u v)
  rw [map_mul,aeval_X] at he
  change _ = (aeval x).toRingHom (rawAugmentation E J v u).det at he
  rw [RingHom.map_det] at he
  change _ = ((rawAugmentation E J v u).map (aeval x)).det at he
  rwa [rawAugmentation_aeval] at he

/-- The normalized determinant alternates in the tail columns. -/
def normalizedAugmentationAlternating {b : ℕ} [Nontrivial (Fin (b+1))]
    (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (J : Matrix (Fin w) (Fin (b+1)) (CoefficientRing K b)) (hJ : J *ᵥ MvPolynomial.X = 0) :
    (Fin w → K) [⋀^Fin (p+1)]→ₗ[K] CoefficientRing K b where
  toMultilinearMap := normalizedAugmentation E J hJ
  map_eq_zero_of_eq' u i j h hij := by
    have he := normalizedAugmentation_mul E J hJ u 0
    have hz : (rawAugmentation E J 0 u).det = 0 := by
      apply Matrix.det_zero_of_column_eq
        (M:=rawAugmentation E J 0 u) (i:=E (Sum.inr i)) (j:=E (Sum.inr j))
      · intro hg
        exact hij (Sum.inr.inj (E.injective hg))
      · intro k
        refine Fin.cases ?_ (fun k => ?_) k
        · change Pi.single (M:=fun _ => CoefficientRing K b) (E (.inl 0)) 1 (E (.inr i)) =
            Pi.single (M:=fun _ => CoefficientRing K b) (E (.inl 0)) 1 (E (.inr j))
          have hi : E (Sum.inl 0) ≠ E (Sum.inr i) := fun e => by have e' := E.injective e; cases e'
          have hj : E (Sum.inl 0) ≠ E (Sum.inr j) := fun e => by have e' := E.injective e; cases e'
          simp [hi.symm,hj.symm]
        · change (E.symm (E (.inr i))).elim (J k) (fun t => MvPolynomial.C (u t k)) =
            (E.symm (E (.inr j))).elim (J k) (fun t => MvPolynomial.C (u t k))
          simp [h]
    exact (mul_eq_zero.mp (he.trans hz)).resolve_left (MvPolynomial.X_ne_zero _)

private def augmentationColumnWeight (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (v : Fin (b+1)) (i : Fin (w+1)) : ℕ :=
  (E.symm i).elim (fun j => if j=v then 0 else 1) (fun _ => 0)

private theorem sum_augmentationColumnWeight (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (v : Fin (b+1)) : (∑ i, augmentationColumnWeight E v i) = b := by
  rw [← Equiv.sum_comp E]
  simp only [augmentationColumnWeight,Equiv.symm_apply_apply,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),ite_eq_left rfl,add_zero]
  have he : (∑ j ∈ Finset.univ.erase v, if j=v then 0 else 1) = ∑ _ ∈ Finset.univ.erase v, 1 := by
    apply Finset.sum_congr rfl
    intro j hj
    exact ite_eq_right (Finset.mem_erase.mp hj).1
  rw [he]
  simp

private theorem rawAugmentation_det_homogeneous (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (J : Matrix (Fin w) (Fin (b+1)) (CoefficientRing K b))
    (hJ : ∀ i j, (J i j).IsHomogeneous 1) (v : Fin (b+1)) (u : Fin (p+1) → Fin w → K) :
    (rawAugmentation E J v u).det.IsHomogeneous b := by
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro σ _
  let P := rawAugmentation E J v u
  change IsHomogeneous (((Equiv.Perm.sign σ : ℤ) : CoefficientRing K b) * ∏ i, P (σ i) i) b
  have hsign : IsHomogeneous (((Equiv.Perm.sign σ : ℤ) : CoefficientRing K b)) 0 := by
    rw [← map_intCast (MvPolynomial.C : K →+* CoefficientRing K b)]
    exact isHomogeneous_C (σ:=Fin (b+1)) ((Equiv.Perm.sign σ : ℤ) : K)
  have hprod' : IsHomogeneous (∏ i, P (σ i) i) (∑ i, augmentationColumnWeight E v i) := by
    by_cases hσ : σ (E (.inl v)) = 0
    · apply IsHomogeneous.prod
      intro i _
      obtain ⟨j,rfl⟩ := E.surjective i
      by_cases h : σ (E j) = 0
      · have hin : j = .inl v := E.injective (σ.injective (h.trans hσ.symm))
        subst j
        rw [h]
        change IsHomogeneous (Pi.single (M:=fun _ => CoefficientRing K b) (E (.inl v)) 1 (E (.inl v))) _
        simp only [Pi.single_eq_same,augmentationColumnWeight,Equiv.symm_apply_apply,
          Sum.elim_inl,ite_true]
        simpa only [map_one] using (isHomogeneous_C (σ:=Fin (b+1)) (1:K))
      · obtain ⟨k,hk⟩ := Fin.exists_succ_eq.mpr h
        rw [← hk]
        cases j with
        | inl j =>
          have hj : j ≠ v := by
            intro hh
            subst j
            exact h hσ
          change IsHomogeneous
            ((E.symm (E (.inl j))).elim (J k) (fun t => MvPolynomial.C (u t k))) _
          simpa [augmentationColumnWeight,hj] using hJ k j
        | inr j =>
          change IsHomogeneous
            ((E.symm (E (.inr j))).elim (J k) (fun t => MvPolynomial.C (u t k))) _
          simpa [augmentationColumnWeight] using (isHomogeneous_C (Fin (b+1)) (u j k))
    · have hzero : P 0 (σ.symm 0) = 0 := by
        change Pi.single (M:=fun _ => CoefficientRing K b) (E (.inl v)) 1 (σ.symm 0) = 0
        rw [Pi.single_eq_of_ne]
        intro h
        apply hσ
        rw [← h,σ.apply_symm_apply]
      have hprod : (∏ i, P (σ i) i) = 0 := Finset.prod_eq_zero (Finset.mem_univ (σ.symm 0))
        (by simpa only [σ.apply_symm_apply] using hzero)
      rw [hprod]
      exact isHomogeneous_zero _ _ _
  simpa only [zero_add,sum_augmentationColumnWeight] using hsign.mul hprod'

theorem normalizedAugmentation_homogeneous {b : ℕ} [Nontrivial (Fin (b+1))] (hb : 0 < b)
    (E : Fin (b+1) ⊕ Fin (p+1) ≃ Fin (w+1))
    (J : Matrix (Fin w) (Fin (b+1)) (CoefficientRing K b)) (hJ : J *ᵥ MvPolynomial.X = 0)
    (hJh : ∀ i j, (J i j).IsHomogeneous 1) (u : Fin (p+1) → Fin w → K) :
    (normalizedAugmentation E J hJ u).IsHomogeneous (b-1) := by
  let q := normalizedAugmentation E J hJ u
  have he : (MvPolynomial.X (0 : Fin (b+1)) * q).IsHomogeneous b := by
    rw [normalizedAugmentation_mul]
    exact rawAugmentation_det_homogeneous E J hJh 0 u
  intro m hm
  have hmem : (MvPolynomial.X 0*q).coeff (Finsupp.single (0 : Fin (b+1)) 1+m) ≠ 0 := by
    rw [coeff_X_mul]
    exact hm
  have eh (e : Fin (b+1) →₀ ℕ) : e.degree = Finsupp.weight (1 : Fin (b+1) → ℕ) e :=
    DFunLike.congr_fun Finsupp.degree_eq_weight_one e
  have h : (Finsupp.single (0 : Fin (b+1)) (1:ℕ)+m).degree = b := by
    rw [eh]
    exact he hmem
  rw [map_add,Finsupp.degree_single] at h
  rw [← eh]
  omega

end
end Foulkes.MarkedBinary
