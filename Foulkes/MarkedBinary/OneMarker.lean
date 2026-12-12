import Foulkes.MarkedBinary.ZeroMarkers
import Foulkes.MarkedBinary.DeletedFactorSpan
import Foulkes.MarkedBinary.FirstMarkedCoefficient
import Mathlib.RingTheory.Localization.FractionRing

namespace Foulkes.MarkedBinary

open MvPolynomial Finset
open scoped BigOperators Classical
noncomputable section

def eraseMarkers {K : Type*} [CommRing K] {q : ℕ} :
    MvPolynomial (FormLetter q) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval (Sum.elim X (fun _ => 0))

theorem eraseMarkers_coeff {K : Type*} [CommRing K] {q : ℕ}
    (P : MvPolynomial (FormLetter q) K) (d : Fin 2 →₀ ℕ) :
    (eraseMarkers P).coeff d = P.coeff (d.sumElim 0) := by
  let f : MvPolynomial (Fin q) K →+* K := eval (fun _ => 0)
  have he : eraseMarkers.toRingHom =
      (MvPolynomial.map f).comp (sumAlgEquiv K (Fin 2) (Fin q)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [eraseMarkers,f]
    · rintro (j | j) <;> simp [eraseMarkers,f]
  change (eraseMarkers.toRingHom P).coeff d = _
  rw [he, RingHom.comp_apply, coeff_map]
  change eval₂Hom (RingHom.id K) (fun _ => 0) ((sumAlgEquiv K (Fin 2) (Fin q) P).coeff d) = _
  rw [eval₂Hom_eq_constantCoeff_of_vars _ (fun _ _ => rfl), RingHom.id_apply]
  exact Foulkes.FrameInterpolation.coeff_sumAlgEquiv P d 0

def binaryTail {q : ℕ} (d : FormIndex q) : Fin 2 →₀ ℕ :=
  (Finsupp.sumFinsuppEquivProdFinsupp d).1

private theorem tail_add_marker {q : ℕ} (h : Fin q) {d : FormIndex q}
    (hd : d (.inr h) = 1) (hsep : ∀ j, j ≠ h → d (.inr j) = 0) :
    (binaryTail d).mapDomain (Sum.inl : Fin 2 → FormLetter q) + Finsupp.single (.inr h) 1 = d := by
  apply Finsupp.ext
  rintro (j | j)
  · rw [Finsupp.add_apply,Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    simp [binaryTail]
  · rw [Finsupp.add_apply,Finsupp.mapDomain_of_notMem_range _ _ (by simp),zero_add]
    by_cases hj : j=h
    · subst j
      simpa using hd.symm
    · simp [Ne.symm hj,hsep j hj]

private theorem remove_one_marker {q : ℕ} (h : Fin q) {d : FormIndex q}
    (hd : d (.inr h) = 1) (hsep : ∀ j, j ≠ h → d (.inr j) = 0) :
    d - Finsupp.single (.inr h) 1 = (binaryTail d).sumElim 0 := by
  rw [Finsupp.sumElim_eq_add,Finsupp.mapDomain_zero,add_zero]
  conv_lhs => rw [← tail_add_marker h hd hsep]
  rw [add_tsub_cancel_right]

def firstBinaryPart {b q : ℕ} {K : Type*} [Field K]
    (f : FactorPolynomial b q →+* K) (i : Fin b) : MvPolynomial (Fin 2) K :=
  C (f (X (Sum.inl (i,0)))) * X 0 + C (f (X (Sum.inl (i,1)))) * X 1

theorem eraseMarkers_formalLinear {b q : ℕ} {K : Type*} [Field K]
    (f : FactorPolynomial b q →+* K) (i : Fin b) :
    eraseMarkers (MvPolynomial.map f (formalLinear i)) = firstBinaryPart f i := by
  simp [formalLinear,firstBinaryPart,eraseMarkers,Fintype.sum_sum_type,
    Fin.sum_univ_two,factorOccurrence]

private theorem map_pderiv_formalCoefficients_tail {b q : ℕ} {K : Type*} [Field K]
    (f : FactorPolynomial b q →+* K) (i : Fin b) (h : Fin q)
    (d : FormIndex q) (hd : d (.inr h) ≤ 1)
    (hsep : d (.inr h) = 1 → ∀ j, j ≠ h → d (.inr j) = 0) :
    f (pderiv (Sum.inr (i,h)) (formalCoefficients b q d)) =
      if d (.inr h)=1 then (∏ j ∈ univ.erase i, firstBinaryPart f j).coeff (binaryTail d) else 0 := by
  rw [pderiv_formalCoefficients_marker, ← coeff_map, map_mul, map_X, coeff_X_mul']
  by_cases hz : d (.inr h) = 0
  · simp [Finsupp.mem_support_iff,hz]
  have h1 : d (.inr h) = 1 := by omega
  simp only [Finsupp.mem_support_iff, h1, ite_true]
  rw [remove_one_marker h h1 (hsep h1), ← eraseMarkers_coeff]
  simp only [map_prod,eraseMarkers_formalLinear,ne_eq,Nat.one_ne_zero,not_false_eq_true,ite_true]

theorem distinct_roots_of_universal_factors {b q : ℕ} :
    let R := FactorPolynomial b q
    let K := FractionRing R
    let f : R →+* K := algebraMap R K
    let a (i : Fin b) := f (X (Sum.inl (i,0)))
    let c (i : Fin b) := f (X (Sum.inl (i,1)))
    (∀ i, a i ≠ 0) ∧ Function.Injective (fun i => -(c i/a i)) := by
  dsimp only
  set R := FactorPolynomial b q
  set K := FractionRing R
  let f : R →+* K := algebraMap R K
  let a (i : Fin b) := f (X (Sum.inl (i,0)))
  let c (i : Fin b) := f (X (Sum.inl (i,1)))
  have hf : Function.Injective f := IsFractionRing.injective R K
  have ha (i : Fin b) : a i ≠ 0 := fun h => X_ne_zero (Sum.inl (i,0)) (hf (h.trans (map_zero f).symm))
  refine ⟨ha,?_⟩
  change Function.Injective (fun i => -(c i/a i))
  intro i j hij
  have he := (div_eq_div_iff (ha i) (ha j)).mp (neg_injective hij)
  have hR : (X (Sum.inl (i,1)) : R)*X (Sum.inl (j,0)) =
      X (Sum.inl (j,1))*X (Sum.inl (i,0)) := by
    apply hf
    simpa only [map_mul] using he
  let z : FactorVariable b q → ℂ := Sum.elim
    (fun p => if p.2=0 then 1 else (p.1.val:ℂ)) (fun _ => 0)
  have hz := congrArg (eval z) hR
  apply Fin.ext
  exact Nat.cast_injective (R:=ℂ) (by simpa [z] using hz)

theorem firstBinaryPart_normalized {b q : ℕ} {K : Type*} [Field K]
    (f : FactorPolynomial b q →+* K) (i : Fin b)
    (hn : f (X (Sum.inl (i,0))) ≠ 0) :
    firstBinaryPart f i =
      C (f (X (Sum.inl (i,0)))) *
        (X 0 - C (-(f (X (Sum.inl (i,1)))/f (X (Sum.inl (i,0))))) * X 1) := by
  have he : f (X (Sum.inl (i,0))) * (-(f (X (Sum.inl (i,1)))/f (X (Sum.inl (i,0))))) =
      -f (X (Sum.inl (i,1))) := by field_simp
  rw [firstBinaryPart,mul_sub, ← mul_assoc, ← map_mul, he, map_neg, neg_mul, sub_neg_eq_add]

/-- First marked coefficients can be assigned independently when no coefficient
involving the differentiated marker contains another marker. -/
theorem separated_marker_derivative_split_zero {b q : ℕ} (hb : 0 < b)
    (F : Equation q) (h : Fin q)
    (formDegree : ∀ d ∈ F.vars, d.degree = b)
    (marked : F.IsWeightedHomogeneous (coefficientMarkerWeight h) 1)
    (separated : ∀ u ∈ F.vars, u (.inr h)=1 → ∀ j, j≠h → u (.inr j)=0)
    (split : aeval (formalCoefficients b q) F = 0)
    (d : FormIndex q) (hd : d ∈ F.vars) (hdpos : 0 < d (.inr h)) :
    aeval (formalCoefficients b q) (pderiv d F) = 0 := by
  let R := FactorPolynomial b q
  let K := FractionRing R
  let f : R →+* K := algebraMap R K
  let a (i : Fin b) := f (X (Sum.inl (i,0)))
  let x (i : Fin b) := -(f (X (Sum.inl (i,1)))/a i)
  have ⟨ha,hx⟩ : (∀ i, a i ≠ 0) ∧ Function.Injective x := distinct_roots_of_universal_factors
  let T := F.vars.filter (fun u => u (.inr h)=1)
  let c (u : FormIndex q) := f (aeval (formalCoefficients b q) (pderiv u F))
  let G : MvPolynomial (Fin 2) K →ₗ[K] K := ∑ u ∈ T, c u • lcoeff K (binaryTail u)
  have hG (P : MvPolynomial (Fin 2) K) : G P = ∑ u ∈ T, P.coeff (binaryTail u) * c u := by
    simp [G,LinearMap.sum_apply,mul_comm]
  have hAnn (i : Fin b) : G (∏ j ∈ univ.erase i, firstBinaryPart f j) = 0 := by
    have hh := congrArg (pderiv (Sum.inr (i,h)) : R → R) split
    rw [map_zero] at hh
    rw [derivation_aeval] at hh
    have hw := congrArg f hh
    simp only [map_zero,map_sum,map_mul] at hw
    rw [hG]
    dsimp only [T]
    rw [Finset.sum_filter]
    convert hw using 1
    apply Finset.sum_congr rfl
    intro u hu
    have hu' := exponent_squarefree_at F marked u hu
    rw [map_pderiv_formalCoefficients_tail f i h u hu' (separated u hu)]
    by_cases hz : u (.inr h) = 1 <;> simp [hz,c]
  let U (i : Fin b) : MvPolynomial (Fin 2) K := ∏ j ∈ univ.erase i, (X 0 - C (x j) * X 1)
  have hnorm (i : Fin b) : G (U i) = 0 := by
    have he (j : Fin b) : firstBinaryPart f j = C (a j) * (X 0 - C (x j) * X 1) :=
      firstBinaryPart_normalized f j (ha j)
    have hh := hAnn i
    simp only [he, Finset.prod_mul_distrib, ← map_prod] at hh
    change G (C (∏ j ∈ univ.erase i, a j) * U i) = 0 at hh
    rw [C_mul',map_smul,smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Finset.prod_ne_zero_iff.mpr (fun j _ => ha j))
  have hSpan : Submodule.span K (Set.range U) ≤ LinearMap.ker G := by
    apply Submodule.span_le.2
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (hnorm i)
  have hd1 : d (.inr h) = 1 := by have h := exponent_squarefree_at F marked d hd; omega
  have htail : (binaryTail d).degree = b-1 := by
    have hh := congrArg Finsupp.degree (tail_add_marker h hd1 (separated d hd hd1))
    rw [map_add,Finsupp.degree_mapDomain,Finsupp.degree_single,formDegree d hd] at hh
    omega
  have hmono := isHomogeneous_monomial (R:=K) 1 htail
  have hspan := deleted_binary_factor_span hb x hx (monomial (binaryTail d) 1) hmono
  have hzero := LinearMap.mem_ker.mp (hSpan hspan)
  rw [hG,Finset.sum_eq_single_of_mem d (mem_filter.mpr ⟨hd,hd1⟩)] at hzero
  · apply (IsFractionRing.injective R K)
    change f (aeval (formalCoefficients b q) (pderiv d F)) = f 0
    rw [map_zero]
    simpa only [c,coeff_monomial,ite_true,mul_one,one_mul] using hzero
  · intro v hv hne
    have hdv := (mem_filter.mp hv).2
    have htailne : binaryTail d ≠ binaryTail v := by
      intro he
      apply hne
      rw [← tail_add_marker h hd1 (separated d hd hd1),
        ← tail_add_marker h hdv (separated v (mem_filter.mp hv).1 hdv),he]
    simp [coeff_monomial,htailne]

/-- Over the complex numbers a coefficient equation using one marker is
detected by split forms throughout the first marker range. -/
theorem one_marker_detection (a b : ℕ) (hab : a+1 ≤ b) : SquarefreeDetection 1 a b := by
  intro F hom formDegree marked split
  apply equation_zero_of_marked_partials 0 F (marked 0)
  intro d hd hdpos
  have hzero := separated_marker_derivative_split_zero (by omega) F 0 formDegree (marked 0)
    (fun _ _ _ j hj => (hj (Subsingleton.elim _ _)).elim) split d hd hdpos
  have hLower : FewerMarkerDetection 1 (a-1) b := by
    apply fewerMarkerDetection_of_smaller_alphabets
    intro n hn
    have he : n=0 := by omega
    subst n
    exact zero_marker_detection _ _ (by omega)
  apply hLower ∅ (by simp) (pderiv d F) hom.pderiv
    (fun v hv => formDegree v (vars_pderiv_subset F d hv)) _ hzero
  intro h
  fin_cases h
  have hd1 : d (.inr 0)=1 := by have h := exponent_squarefree_at F (marked 0) d hd; omega
  simpa using (marked 0).pderiv (i:=d) (n':=0) (by simp [coefficientMarkerWeight,hd1])

end
end Foulkes.MarkedBinary
