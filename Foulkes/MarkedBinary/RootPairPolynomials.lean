import Foulkes.MarkedBinary.RootDifferences

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

abbrev RootPolynomial (b : ℕ) := MvPolynomial (Fin b) ℂ

def rootLinear {b : ℕ} (i : Fin b) : MvPolynomial (Fin 2) (RootPolynomial b) :=
  X 0 + C (X i) * X 1

def rootProduct {b : ℕ} (S : Finset (Fin b)) : MvPolynomial (Fin 2) (RootPolynomial b) :=
  ∏ i ∈ S, rootLinear i

/-- Joint-marker evaluation with coefficients in an arbitrary complex algebra. -/
def jointMarkerFormOver {R : Type*} [CommRing R] [Algebra ℂ R]
    (F : Equation 2) (A D : MvPolynomial (Fin 2) R) : R :=
  ∑ d ∈ F.vars,
    ((X (Sum.inr 0) * X (Sum.inr 1) : MvPolynomial (FormLetter 2) R) * rename Sum.inl D).coeff d *
      aeval (fun r => (rename (Sum.inl : Fin 2 → FormLetter 2) A).coeff r) (pderiv d F)

theorem map_jointMarkerFormOver {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (F : Equation 2) (A D : MvPolynomial (Fin 2) R) :
    f (jointMarkerFormOver F A D) =
      jointMarkerFormOver F (MvPolynomial.map f.toRingHom A) (MvPolynomial.map f.toRingHom D) := by
  have he : f.comp (aeval (fun r => (rename (Sum.inl : Fin 2 → FormLetter 2) A).coeff r)) =
      aeval (fun r => (rename (Sum.inl : Fin 2 → FormLetter 2) (MvPolynomial.map f.toRingHom A)).coeff r) := by
    apply MvPolynomial.algHom_ext
    intro r
    simp only [AlgHom.comp_apply,aeval_X]
    change f.toRingHom ((rename Sum.inl A).coeff r) = _
    rw [← coeff_map, MvPolynomial.map_rename]
  unfold jointMarkerFormOver
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_mul, ← AlgHom.comp_apply, he]
  congr 1
  change f.toRingHom (((X (Sum.inr 0) * X (Sum.inr 1) : MvPolynomial (FormLetter 2) R) *
    rename Sum.inl D).coeff d) = _
  rw [← coeff_map]
  simp only [map_mul,map_X,MvPolynomial.map_rename]

theorem jointMarkerFormOver_complex (F : Equation 2) (A D : Binary) :
    jointMarkerFormOver F A D = jointMarkerForm F A D := by
  simp only [jointMarkerFormOver,jointMarkerForm,aeval_eq_eval]
  rfl

theorem eval_rootProduct {b : ℕ} (S : Finset (Fin b)) (x : Fin b → ℂ) :
    MvPolynomial.map (aeval x : RootPolynomial b →ₐ[ℂ] ℂ).toRingHom (rootProduct S) =
      ∏ i ∈ S, binaryLinear ![1,x i] := by
  simp [rootProduct,rootLinear,binaryLinear,Fin.sum_univ_two]

def rootJoint {b : ℕ} (F : Equation 2) (i j : Fin b) : RootPolynomial b :=
  jointMarkerFormOver F (rootProduct univ) (rootProduct ((univ.erase i).erase j))

def rootPair {b : ℕ} (F : Equation 2) (i j : Fin b) : RootPolynomial b :=
  (X j-X i) * rootJoint F i j

def rootPotential {b : ℕ} (F : Equation 2) (i : Fin b) : RootPolynomial b :=
  C ((b:ℂ)⁻¹) * ∑ j, rootPair F i j

private theorem eval_rootJoint {b : ℕ} (F : Equation 2) (i j : Fin b) (x : Fin b → ℂ) :
    eval x (rootJoint F i j) =
      jointMarkerForm F (∏ k, binaryLinear ![1,x k])
        (∏ k ∈ (univ.erase i).erase j, binaryLinear ![1,x k]) := by
  rw [← MvPolynomial.aeval_eq_eval (S₁:=ℂ)]
  unfold rootJoint
  rw [map_jointMarkerFormOver,eval_rootProduct,eval_rootProduct,jointMarkerFormOver_complex]

theorem eval_rootPair {b : ℕ} (F : Equation 2) (i j : Fin b) (x : Fin b → ℂ) :
    eval x (rootPair F i j) = pairMarkerEntry F (fun k => ![1,x k]) i j := by
  simp only [rootPair, map_mul,map_sub,eval_X,eval_rootJoint]
  simp [pairMarkerEntry, binaryBracket, deleteTwo]

theorem rootPotential_difference {b : ℕ} (F : Equation 2) (i j : Fin b) :
    rootPotential F i-rootPotential F j = rootPair F i j := by
  apply MvPolynomial.funext
  intro x
  simp only [rootPotential,map_sub,map_mul,eval_C,map_sum,eval_rootPair]
  exact (pairMarkerEntry_potential F (fun k => ![1,x k]) i j).symm

private theorem rootProduct_equivariant {b : ℕ} (S : Finset (Fin b)) (x : Fin b → ℂ) (σ : Equiv.Perm (Fin b)) :
    (∏ i ∈ S, binaryLinear ![1,x (σ i)]) = ∏ i ∈ S.map σ.toEmbedding, binaryLinear ![1,x i] :=
  (Finset.prod_map S σ.toEmbedding (fun j => binaryLinear ![1,x j])).symm

private theorem map_univ_erase_erase {b : ℕ} (σ : Equiv.Perm (Fin b)) (i j : Fin b) :
    ((univ.erase i).erase j).map σ.toEmbedding = (univ.erase (σ i)).erase (σ j) := by
  ext t
  obtain ⟨k,rfl⟩ := σ.surjective t
  simp

private theorem rootJoint_equivariant {b : ℕ} (F : Equation 2)
    (σ : Equiv.Perm (Fin b)) (i j : Fin b) :
    rename σ (rootJoint F i j) = rootJoint F (σ i) (σ j) := by
  apply MvPolynomial.funext
  intro x
  rw [eval_rename, eval_rootJoint, eval_rootJoint]
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ (fun k => binaryLinear ![1,x k]), rootProduct_equivariant, map_univ_erase_erase]

theorem rootPotential_equivariant {b : ℕ} (F : Equation 2)
    (σ : Equiv.Perm (Fin b)) (i : Fin b) :
    rename σ (rootPotential F i) = rootPotential F (σ i) := by
  have he (j : Fin b) : rename σ (rootPair F i j) = rootPair F (σ i) (σ j) := by
    simp only [rootPair,map_mul,map_sub,rename_X,rootJoint_equivariant]
  simp only [rootPotential,map_mul,rename_C,map_sum,he]
  rw [Equiv.sum_comp σ (fun j => rootPair F (σ i) j)]

private theorem rootJoint_swap {b : ℕ} (F : Equation 2) (i j : Fin b) :
    rename (Equiv.swap i j) (rootJoint F i j) = rootJoint F i j := by
  rw [rootJoint_equivariant,Equiv.swap_apply_left,Equiv.swap_apply_right]
  unfold rootJoint
  congr 2
  ext k
  simp only [mem_erase,mem_univ,and_true]
  tauto

theorem rootPotential_cubic {b : ℕ} (F : Equation 2)
    (repeated : ∀ l : Fin 2 → ℂ, ∀ H : Binary, H.IsHomogeneous (b-2) →
      jointMarkerForm F (binaryLinear l^2*H) H = 0) (i j : Fin b) :
    (X i-X j)^3 ∣ rootPotential F i-rootPotential F j := by
  by_cases h : i=j
  · subst j
    simp
  have hdiag (x : Fin b → ℂ) (hx : x i=x j) : eval x (rootJoint F i j) = 0 := by
    rw [eval_rootJoint]
    let H : Binary := ∏ k ∈ (univ.erase i).erase j, binaryLinear ![1,x k]
    have hH : H.IsHomogeneous (b-2) := by
      have he := IsHomogeneous.prod ((univ.erase i).erase j) (fun k => binaryLinear ![1,x k])
        (fun _ => 1) (fun k _ => binaryLinear_homogeneous ![1,x k])
      simpa [H, card_erase_of_mem (mem_erase.mpr ⟨Ne.symm h,mem_univ j⟩),
        card_erase_of_mem (mem_univ i),Nat.sub_sub] using he
    have ha : (∏ k, binaryLinear ![1,x k]) = (binaryLinear ![1,x i])^2 * H := by
      rw [← Finset.mul_prod_erase univ _ (mem_univ i),
        ← Finset.mul_prod_erase (univ.erase i) _ (a:=j) (mem_erase.mpr ⟨Ne.symm h,mem_univ j⟩),
        ← hx, ← mul_assoc, ← pow_two]
    rw [ha]
    exact repeated _ H hH
  obtain ⟨Q,hQ⟩ := square_difference_dvd_of_swap h (rootJoint F i j) (rootJoint_swap F i j) hdiag
  rw [rootPotential_difference,rootPair,hQ,show (X j-X i : RootPolynomial b) = -(X i-X j) by ring]
  refine ⟨-Q,by ring⟩

private theorem degreeOf_rootLinear_coeff {b : ℕ} (i k : Fin b) (d : Fin 2 →₀ ℕ) :
    ((rootLinear i).coeff d).degreeOf k ≤ if k=i then 1 else 0 := by
  simp only [rootLinear, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul,coeff_X,
    mul_ite,mul_one,mul_zero]
  apply (degreeOf_add_le _ _ _).trans
  apply max_le
  · split_ifs <;> simp
  · by_cases hd : Finsupp.single (1:Fin 2) (1:ℕ) = d <;> simp [hd,degreeOf_X]

private theorem degreeOf_rootProduct_coeff {b : ℕ} (S : Finset (Fin b)) (k : Fin b) (d : Fin 2 →₀ ℕ) :
    ((rootProduct S).coeff d).degreeOf k ≤ if k∈S then 1 else 0 := by
  induction S using Finset.induction_on generalizing d with
  | empty =>
    simp only [rootProduct,prod_empty,coeff_one,notMem_empty,ite_false]
    split_ifs <;> simp
  | @insert i S hi ih =>
    simp only [rootProduct,Finset.prod_insert hi,coeff_mul]
    apply (degreeOf_sum_le _ _ _).trans
    apply Finset.sup_le
    intro p _
    apply (degreeOf_mul_le _ _ _).trans
    have he := Nat.add_le_add (degreeOf_rootLinear_coeff i k p.1) (ih p.2)
    apply he.trans
    by_cases hk : k=i
    · subst k
      simp [hi]
    · simp [hk]

private theorem degreeOf_rootProduct_renamed {b : ℕ} (S : Finset (Fin b)) (k : Fin b) (d : FormIndex 2) :
    ((rename (Sum.inl : Fin 2 → FormLetter 2) (rootProduct S)).coeff d).degreeOf k ≤
      if k∈S then 1 else 0 := by
  by_cases hz : (rename (Sum.inl : Fin 2 → FormLetter 2) (rootProduct S)).coeff d = 0
  · simp [hz]
  · obtain ⟨e,rfl,_⟩ := coeff_rename_ne_zero _ _ _ hz
    rw [coeff_rename_mapDomain _ Sum.inl_injective]
    exact degreeOf_rootProduct_coeff S k e

private theorem degreeOf_rootProduct_paired {b : ℕ} (S : Finset (Fin b)) (k : Fin b) (d : FormIndex 2) :
    (((X (Sum.inr 0) * X (Sum.inr 1) : MvPolynomial (FormLetter 2) (RootPolynomial b)) *
      rename Sum.inl (rootProduct S)).coeff d).degreeOf k ≤ if k∈S then 1 else 0 := by
  simp only [mul_assoc,coeff_X_mul']
  by_cases h0 : Sum.inr (0:Fin 2) ∈ d.support
  · by_cases h1 : Sum.inr (1:Fin 2) ∈ (d-Finsupp.single (Sum.inr 0) 1).support
    · simp only [h0,h1,ite_true]
      exact degreeOf_rootProduct_renamed S k _
    · simp [h0,h1]
  · simp [h0]

private theorem degreeOf_aeval_one {σ τ : Type*} (F : MvPolynomial σ ℂ) {a : ℕ}
    (hom : F.IsHomogeneous a) (P : σ → MvPolynomial τ ℂ) (k : τ)
    (hP : ∀ i, (P i).degreeOf k ≤ 1) : (aeval P F).degreeOf k ≤ a := by
  rw [← F.support_sum_monomial_coeff,map_sum]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro d hd
  rw [monomial_eq,Finsupp.prod,map_mul]
  have hC (s : ℂ) : aeval P (C s) = C s := by simp
  simp only [hC,map_prod,map_pow,aeval_X]
  apply (degreeOf_C_mul_le _ _ _).trans
  apply (degreeOf_prod_le _ _ _).trans
  have hp (i : σ) : ((P i)^d i).degreeOf k ≤ d i := by
    have he := (degreeOf_pow_le k (P i) (d i)).trans (Nat.mul_le_mul_left (d i) (hP i))
    simpa only [Nat.mul_one] using he
  apply (Finset.sum_le_sum (fun i _ => hp i)).trans
  have hf := hom (mem_support_iff.mp hd)
  change d.weight (fun _ => (1:ℕ)) = a at hf
  rw [← Finsupp.degree_apply,Finsupp.degree_eq_weight_one,hf]

private theorem rootJoint_degreeOf {a b : ℕ} (F : Equation 2) (hom : F.IsHomogeneous a) (i j k : Fin b) :
    (rootJoint F i j).degreeOf k ≤ (if k ∈ (univ.erase i).erase j then 1 else 0) + (a-1) := by
  unfold rootJoint jointMarkerFormOver
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro d _
  apply (degreeOf_mul_le _ _ _).trans
  apply Nat.add_le_add
  · exact degreeOf_rootProduct_paired _ _ _
  · exact degreeOf_aeval_one _ (hom.pderiv (i:=d)) _ _ (fun p => by
      simpa using degreeOf_rootProduct_renamed univ k p)

private theorem rootPair_degreeOf {a b : ℕ} (ha : 0 < a) (F : Equation 2)
    (hom : F.IsHomogeneous a) (i j k : Fin b) : (rootPair F i j).degreeOf k ≤ a := by
  unfold rootPair
  apply (degreeOf_mul_le _ _ _).trans
  apply (Nat.add_le_add_left (rootJoint_degreeOf F hom i j k) _).trans
  have hX := degreeOf_sub_le k (X j : RootPolynomial b) (X i)
  simp only [degreeOf_X] at hX
  by_cases hk : k=i ∨ k=j
  · have he : ¬ k ∈ (univ.erase i).erase j := by
      rcases hk with h | h <;> simp [h]
    rw [ite_eq_right_iff.mpr (fun hn => False.elim (he hn)),zero_add]
    have hf : (X j-X i : RootPolynomial b).degreeOf k ≤ 1 := by
      apply hX.trans
      split_ifs <;> decide
    omega
  · have hk' : k≠i ∧ k≠j := by simpa using hk
    have hf : (X j-X i : RootPolynomial b).degreeOf k = 0 := by simpa [hk'.1,hk'.2] using hX
    have hm : k∈(univ.erase i).erase j := by simp [hk'.1,hk'.2]
    simp [hf,hm,show 1+(a-1)=a by omega]

theorem rootPotential_degreeOf {a b : ℕ} (ha : 0 < a) (F : Equation 2)
    (hom : F.IsHomogeneous a) (i k : Fin b) : (rootPotential F i).degreeOf k ≤ a := by
  unfold rootPotential
  apply (degreeOf_C_mul_le _ _ _).trans
  apply (degreeOf_sum_le _ _ _).trans
  exact Finset.sup_le fun j _ => rootPair_degreeOf ha F hom i j k

/-- The Wronskian root cocycle has bounded individual degree, cubic pair
differences, and the permutation law required by the rigidity hypothesis. -/
theorem rootPair_zero_of_cubic_rigidity (rigid : CubicRootDifferenceRigidity)
    {a b : ℕ} (hab : a+2 ≤ b) (ha : 0 < a) (F : Equation 2) (hom : F.IsHomogeneous a)
    (repeated : ∀ l : Fin 2 → ℂ, ∀ H : Binary, H.IsHomogeneous (b-2) →
      jointMarkerForm F (binaryLinear l^2*H) H = 0) :
    ∀ i j : Fin b, rootPair F i j = 0 := by
  intro i j
  rw [← rootPotential_difference, rigid hab (rootPotential F)
    (fun t k => rootPotential_degreeOf ha F hom t k)
    (rootPotential_cubic F repeated) (rootPotential_equivariant F) i j,sub_self]

end
end Foulkes.MarkedBinary
